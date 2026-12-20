import A211384Track22FiniteReturnWidest
import A211384Track22FiniteCornerRiseRetain

/-!
# Covering a quotient divisor by at most one deletion per prime
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem return_support_finset {l : Finset Nat} {f : Nat → Nat}
    (hs : 0<s) (hl : ∀ i∈l,0<f i) (hd : s∣l.lcm f) :
    ∃ e⊆l,e.card≤s.primeFactors.card ∧ s∣∏ i∈e,f i := by
  let P := fun n=>∃ e : Finset Nat,e⊆l ∧ e.card=n ∧ s∣e.lcm f
  obtain ⟨_,⟨e,he,rfl,hg⟩,ht⟩ := least_of_exists (P:=P) ⟨_,l,Finset.Subset.refl _,rfl,hd⟩
  refine ⟨e,he,?_,Nat.dvd_trans hg (Finset.lcm_dvd fun _ hi=>Finset.dvd_prod_of_mem f hi)⟩
  have hu (i : Nat) (hi : i∈e) :
      ∃ t∈s.primeFactors,∃ k,t^k∣f i ∧ ¬t^k∣(e.erase i).lcm f := by
    have hh : ¬s∣(e.erase i).lcm f := fun h=>ht _ (Finset.card_lt_card (Finset.erase_ssubset hi))
      ⟨e.erase i,Finset.Subset.trans (Finset.erase_subset _ _) he,rfl,h⟩
    have hv : 0<(e.erase i).lcm f :=
      Nat.pos_of_dvd_of_pos (Finset.lcm_dvd fun _ hj=>Finset.dvd_prod_of_mem f hj)
        (Finset.prod_pos fun j hj=>hl j (he (Finset.mem_erase.mp hj).2))
    obtain ⟨t,k,hr,hk,h₁,h₂⟩ := corner_factor hs hv hh
    have h₃ := Nat.dvd_trans (dvd_pow_self t hk.ne') h₁
    refine ⟨t,Nat.mem_primeFactors.mpr ⟨prime_iff.mp hr,h₃,hs.ne'⟩,k,?_,h₂⟩
    have h₄ := Nat.dvd_trans h₁ hg
    have h₅ := show (insert i (e.erase i)).lcm f=Nat.lcm (f i) ((e.erase i).lcm f) by rw [Finset.lcm_insert];rfl
    rw [Finset.insert_erase hi] at h₅
    rw [h₅] at h₄
    exact (rise_two_powers (hl i (he hi)) hv hr h₄).resolve_right h₂
  choose! g hg using hu
  apply Finset.card_le_card_of_injOn g
  · exact fun _ hi=>(hg _ hi).1
  intro i hi j hj heq
  obtain ⟨k,h₁,h₂⟩ := (hg i hi).2
  obtain ⟨d,h₃,h₄⟩ := (hg j hj).2
  rw [heq] at h₁ h₂
  by_contra hn
  rcases le_total k d with hh|hh
  · exact h₂ (Nat.dvd_trans (Nat.pow_dvd_pow _ hh)
      (Nat.dvd_trans h₃ (Finset.dvd_lcm (Finset.mem_erase.mpr ⟨Ne.symm hn,hj⟩))))
  exact h₄ (Nat.dvd_trans (Nat.pow_dvd_pow _ hh)
    (Nat.dvd_trans h₁ (Finset.dvd_lcm (Finset.mem_erase.mpr ⟨hn,hi⟩))))

theorem return_support (hp : IsPrime p) (hz : 0<z) (ha : a (p*z)=modulus (p*z))
    (hd : s∣Q p z) :
    ∃ e⊆z.primeFactors.erase p,e.card≤s.primeFactors.card ∧ s∣∏ r∈e,spanRisePart p z r := by
  have hm := hp.large
  apply return_support_finset (Nat.pos_of_dvd_of_pos hd (q_pos (by omega) hz))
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

end A211384Rounding
#print axioms A211384Rounding.return_support_finset
#print axioms A211384Rounding.return_support
