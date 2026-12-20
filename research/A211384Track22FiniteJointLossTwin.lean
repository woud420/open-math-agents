import A211384Track22FiniteJointLossStripRate
import A211384Track22FiniteReturnCore

/-!
# Retaining the LCM instead of the product for a two-prime payment
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem joint_pair_support (hp : IsPrime p) (hz : 0<z) (ha : a (p*z)=modulus (p*z))
    (hd : s∣Q p z) :
    ∃ e⊆z.primeFactors.erase p,e.card≤s.primeFactors.card ∧ s∣e.lcm (spanRisePart p z) := by
  have hm := hp.large
  apply return_lcm_support (Nat.pos_of_dvd_of_pos hd (q_pos (by omega) hz))
  · intro r hr
    exact Nat.pos_of_dvd_of_pos (residual_dvd ..) (positive (Nat.mul_pos (by omega : 0<p)
      (tie_mass_div (Finset.mem_erase.mp hr).2).1))
  apply Nat.dvd_trans hd
  rw [reset_quotient ha]
  by_contra he
  obtain ⟨r,x,hr,hn,hx,hh⟩ := factor_missing hp hz he
  have ht := Nat.pos_of_mul_pos_left (show 0<r*x by omega)
  have hv : r∈z.primeFactors.erase p := Finset.mem_erase.mpr ⟨hn,Nat.mem_primeFactors.mpr
    ⟨prime_iff.mp hr,⟨x,hx⟩,hz.ne'⟩⟩
  apply hh
  have hu := Finset.dvd_lcm (f:=spanRisePart p z) hv
  rw [hx]
  rwa [spanRisePart,hx,Nat.mul_div_cancel_left _ (Nat.zero_lt_of_lt hr.large),
    ←quot p x,←quot r x,residual_scale (q_pos (by omega) ht) (positive ht)] at hu

theorem Peak.joint_pair_lcm (h : Peak p q z) (hz : 27≤z) (hc : ¬Nat.Prime z)
    (hs : (test p q z).oneSided (a (z-1)+2)) (hf : (test p q z).fits (a (z-1)+2))
    (hp : ReturnRough p z 1) (hd : s∣Q p z) (ht : s.primeFactors.card≤2)
    (hy : a (z-1)<6*s) : ∃ r∈z.primeFactors, ∃ t∈z.primeFactors,
      p<r ∧ r<t ∧ ¬ReturnEdge p r t ∧ s∣Nat.lcm (spanRisePart p z r) (spanRisePart p z t) := by
  have hb (u : Nat) (hu : u∈z.primeFactors) : 6≤a (z/u) := by
    obtain ⟨hm,hd,_⟩ := Nat.mem_primeFactors.mp hu
    have hx := (tie_mass_div hu).1
    have he := Nat.mul_div_cancel' hd
    have hx' : 1<z/u := by
      by_contra! ha
      rw [show z/u=1 by omega,Nat.mul_one] at he
      exact hc (he ▸ hm)
    have ha : ¬IsPrime (z/u) := by
      intro hm'
      have hh : Peak p q (u*(z/u)) := by rwa [he]
      exact hh.step_loss (by omega) (prime_iff.mpr hm) hm' (b:=a (z-1)+2) (by omega)
        (by rwa [he]) (by rwa [he])
    have h₂ : z/u≠2 := fun h₂=>ha (by rw [h₂];exact twoPrime)
    have h₃ : z/u≠3 := fun h₃=>ha (by rw [h₃];exact threePrime)
    rw [←show a 4=6 by decide];exact term_mono (by omega)
  have ha := (h.step_resets (by omega) (by omega) hs hf).2.1
  obtain ⟨e,he,hl,hg⟩ := joint_pair_support h.pair.left (by omega) ha hd
  have hi := h.pair.left.large
  have hj := h.pair.right.large
  have hn := Nat.le_mul_of_pos_left z (Nat.mul_pos (Nat.zero_lt_of_lt hi) (Nat.zero_lt_of_lt hj))
  have hv (u : Nat) (hu : u∈e) : u∈z.primeFactors ∧ p<u ∧ spanRisePart p z u∣Q p (z/u) := by
    obtain ⟨hr,hu⟩ := Finset.mem_erase.mp (he hu)
    have hm := hp u hu hr
    simp only [ne_eq,not_true_eq_false,and_false,if_false,Nat.pow_one] at hm
    have hx := (tie_mass_div hu).1
    refine ⟨hu,hm,?_⟩
    apply (residual_spec (positive (Nat.mul_pos (by omega : 0<p) hx))).mpr
    rw [←quot p (z/u)]
    exact Nat.mul_dvd_mul_left _ (divides (Nat.div_dvd_of_dvd (Nat.mem_primeFactors.mp hu).2.1))
  have hh := Nat.dvd_trans (Nat.dvd_trans hg (Finset.lcm_dvd fun _ hi=>Finset.dvd_prod_of_mem _ hi)) (Finset.prod_dvd_prod_of_dvd _ _ fun u hu=>(hv u hu).2.2)
  have hs' := Nat.le_of_dvd (Finset.prod_pos fun u hu=>q_pos (by omega : 0<p)
    (tie_mass_div (hv u hu).1).1) hh
  have hy' := lt_of_lt_of_le hy (Nat.mul_le_mul_left _ hs')
  have h₁ : e.card=2 := by
    by_contra h₁
    by_cases h₀ : e.card=0
    · rw [Finset.card_eq_zero.mp h₀,Finset.prod_empty] at hy'
      have := step_base_size (by omega : 26≤z)
      omega
    obtain ⟨r,rfl⟩ := Finset.card_eq_one.mp (by omega : e.card=1)
    rw [Finset.prod_singleton] at hy'
    obtain ⟨hr,hr',_⟩ := hv r (Finset.mem_singleton_self _)
    have hw := Nat.mul_lt_mul_of_pos_right hr' (tie_mass_div hr).1
    rw [Nat.mul_div_cancel' (Nat.mem_primeFactors.mp hr).2.1] at hw
    rw [Nat.mul_comm] at hy'
    exact Nat.not_lt_of_ge (le_trans (Nat.mul_le_mul_left _ (hb r hr))
      (by rw [quot];exact term_mono (by omega))) hy'
  obtain ⟨r,t,ht',heq⟩ := Finset.card_eq_two.mp h₁
  obtain ⟨hr,hr',_⟩ := hv r (by rw [heq];simp)
  obtain ⟨hw,hw',_⟩ := hv t (by rw [heq];simp)
  rw [heq,Finset.prod_pair ht'] at hy' hs'
  rw [heq,Finset.lcm_insert,Finset.lcm_singleton,normalize_eq] at hg
  rcases lt_or_gt_of_ne ht' with hl|hl
  · exact ⟨r,hr,t,hw,hr',hl,(fun he=>Nat.not_lt_of_ge
      (h.before.return_two_rises hz hc hn hi hr hw (hb _ hr) (hb _ hw) he) hy'),hg⟩
  rw [Nat.mul_comm (Q p (z/r))] at hy'
  change s∣Nat.lcm (spanRisePart p z r) (spanRisePart p z t) at hg
  rw [Nat.lcm_comm] at hg
  exact ⟨t,hw,r,hr,hw',hl,(fun he=>Nat.not_lt_of_ge
    (h.before.return_two_rises hz hc hn hi hw hr (hb _ hw) (hb _ hr) he) hy'),hg⟩

end A211384Rounding
#print axioms A211384Rounding.joint_pair_support
#print axioms A211384Rounding.Peak.joint_pair_lcm
