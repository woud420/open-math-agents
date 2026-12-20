import A211384Track22FiniteJointLossPlacePair

/-!
# Two large prime powers without a constant-factor restriction
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem Peak.joint_place_eq (h : Peak 2 q z) (hc : ¬Nat.Prime z)
    (hr : r∈z.primeFactors) (ht : t∈z.primeFactors) (hp : 2<r) (hi : r<t)
    (hy : a (z-1)<Q 2 (z/r)*Q 2 (z/t)*a (z/29))
    (hd : s∣Nat.lcm (spanRisePart 2 z r) (spanRisePart 2 z t)) :
    ∃ x,z=15*x ∧ s∣residual (Nat.lcm (a (10*x)) (a (6*x))) (a z) := by
  have := h.pair.right.large
  have hn := Nat.le_mul_of_pos_left z (by omega : 0<2*q)
  obtain ⟨rfl,rfl⟩ : r=3 ∧ t=5 := by
    by_contra hh
    rcases joint_places_two (Nat.mem_primeFactors.mp hr).1
      (Nat.mem_primeFactors.mp ht).1 hp hi hh with hl|hl
    · exact Nat.not_lt_of_ge (h.before.joint_place_shift hc hn hr ht hl) hy
    rw [Nat.mul_comm (Q ..)] at hy
    exact Nat.not_lt_of_ge (h.before.joint_place_shift hc hn ht hr hl) hy
  have := (Nat.mem_primeFactors.mp hr).2.1
  have := (Nat.mem_primeFactors.mp ht).2.1
  have := h.base
  refine ⟨z/15,by omega,?_⟩
  rw [face_merge_lcm (positive (by omega)) (positive (by omega)),
    show 10*(z/15)=2*(z/3) by omega,show 6*(z/15)=2*(z/5) by omega]
  exact hd

theorem Peak.joint_place_cover (h : Peak 2 q z) (hz : 29≤z) (hc : ¬Nat.Prime z)
    {e : Finset Nat} (he : e⊆z.primeFactors.erase 2) (ht : e.card≤2)
    (hg : s∣e.lcm (spanRisePart 2 z))
    (hy : a (z-1)<a (z/29)*s) : ∃ x,z=15*x ∧ s∣residual (Nat.lcm (a (10*x)) (a (6*x))) (a z) := by
  have hi := h.pair.left.large
  have hj := h.pair.right.large
  have hn := Nat.le_mul_of_pos_left z (Nat.mul_pos (Nat.zero_lt_of_lt hi) (Nat.zero_lt_of_lt hj))
  have hv (u : Nat) (hu : u∈e) : u∈z.primeFactors ∧ 2<u ∧ spanRisePart 2 z u∣Q 2 (z/u) := by
    obtain ⟨hr,hu⟩ := Finset.mem_erase.mp (he hu)
    have h₂ := (Nat.mem_primeFactors.mp hu).1.two_le
    have hm : 2<u := by omega
    have hx := (tie_mass_div hu).1
    refine ⟨hu,hm,?_⟩
    apply (residual_spec (positive (Nat.mul_pos (by omega : 0<2) hx))).mpr
    rw [←quot 2 (z/u)]
    exact Nat.mul_dvd_mul_left _ (divides (Nat.div_dvd_of_dvd (Nat.mem_primeFactors.mp hu).2.1))
  have hh := Nat.dvd_trans (Nat.dvd_trans hg (Finset.lcm_dvd fun _ hi=>Finset.dvd_prod_of_mem _ hi)) (Finset.prod_dvd_prod_of_dvd _ _ fun u hu=>(hv u hu).2.2)
  have hs' := Nat.le_of_dvd (Finset.prod_pos fun u hu=>q_pos (by omega : 0<2)
    (tie_mass_div (hv u hu).1).1) hh
  have hy' := lt_of_lt_of_le hy (Nat.mul_le_mul_left _ hs')
  have h₁ : e.card=2 := by
    by_contra h₁
    by_cases h₀ : e.card=0
    · rw [Finset.card_eq_zero.mp h₀,Finset.prod_empty] at hy'
      have := term_mono (by omega : z/29≤z-1)
      omega
    obtain ⟨r,rfl⟩ := Finset.card_eq_one.mp (by omega : e.card=1)
    rw [Finset.prod_singleton] at hy'
    obtain ⟨hr,hr',_⟩ := hv r (Finset.mem_singleton_self _)
    rw [Nat.mul_comm] at hy'
    exact Nat.not_lt_of_ge (le_trans (Nat.mul_le_mul_left _ (term_mono (by omega : z/29≤z/5)))
      (h.before.joint_place_one hc hn hr hr')) hy'
  obtain ⟨r,t,ht',heq⟩ := Finset.card_eq_two.mp h₁
  obtain ⟨hr,hr',_⟩ := hv r (by rw [heq];simp)
  obtain ⟨hw,hw',_⟩ := hv t (by rw [heq];simp)
  rw [heq,Finset.prod_pair ht'] at hy' hs'
  rw [heq,Finset.lcm_insert,Finset.lcm_singleton,normalize_eq] at hg
  change s∣Nat.lcm (spanRisePart 2 z r) (spanRisePart 2 z t) at hg
  rw [Nat.mul_comm (a _)] at hy'
  rcases lt_or_gt_of_ne ht' with hl|hl
  · exact h.joint_place_eq hc hr hw hr' hl hy' hg
  rw [Nat.mul_comm (Q ..)] at hy'
  rw [Nat.lcm_comm] at hg
  exact h.joint_place_eq hc hw hr hw' hl hy' hg

theorem Peak.joint_place_full (h : Peak 2 q z) (hz : 29≤z) (hc : ¬Nat.Prime z)
    (hs : (test 2 q z).oneSided (a (z-1)+2)) (hf : (test 2 q z).fits (a (z-1)+2))
    (hd : s∣Q 2 z) (ht : s.primeFactors.card≤2)
    (hy : a (z-1)<a (z/29)*s) : ∃ x,z=15*x ∧ s∣residual (Nat.lcm (a (10*x)) (a (6*x))) (a z) := by
  have ha := (h.step_resets (by omega) (by omega) hs hf).2.1
  obtain ⟨e,he,hl,hg⟩ := joint_pair_support h.pair.left (by omega) ha hd
  exact h.joint_place_cover hz hc he (le_trans hl ht) hg hy

end A211384Rounding
#print axioms A211384Rounding.Peak.joint_place_eq
#print axioms A211384Rounding.Peak.joint_place_cover
#print axioms A211384Rounding.Peak.joint_place_full
