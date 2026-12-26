import A211384Track22RecoverStepFactor

/-!
# A uniform cost for quotient changes at composite multipliers
-/

namespace A211384Rounding.LastFall

variable {n p q z x y i j u v t b d c k l r s w : ℕ}

open Finset

theorem step_power (hr : 0 < r) (hh : (r+1)*x ≤ r*y) : 2*x^r ≤ y^r := by
  have h₁ : 2*r^r ≤ (r+1)^r := by
    have h₂ : (0:ℝ) < r := by exact_mod_cast hr
    have h₃ := one_add_mul_le_pow (show (-2:ℝ) ≤ 1/r by
      have : (0:ℝ) ≤ 1/r := by positivity
      linarith) r
    rw [show 1+(r:ℝ)*(1/r)=2 by field_simp;ring,
      show 1+1/(r:ℝ)=((r:ℝ)+1)/r by field_simp,div_pow] at h₃
    exact_mod_cast (le_div_iff₀ (pow_pos h₂ r)).mp h₃
  have h₂ := Nat.pow_le_pow_left hh r
  rw [Nat.mul_pow,Nat.mul_pow] at h₂
  apply Nat.le_of_mul_le_mul_left _ (Nat.pow_pos hr (n:=r))
  exact (le_of_eq (by ring)).trans ((Nat.mul_le_mul_right _ h₁).trans h₂)

def changeSet (k w : ℕ) :=
  (Icc 3 w).filter fun i => k*i ≤ w ∧ Q k (i-1) ≠ Q k i

theorem change_count (hc : ScaleCap b r w) (hr : 0 < r)
    (hf : ∀ p, p.Prime → p ∣ k → p ≤ b) (hk : 0 < k) :
    #(changeSet k w) ≤ #k.divisors * (r*Nat.log 2 (a w)+r) := by
  have hh : changeSet k w ⊆ k.divisors.biUnion (fun d => scaledHeavy w w d r) := by
    intro i hi
    obtain ⟨hm,hw,he⟩ := mem_filter.mp hi
    have ht := (mem_Icc.mp hm).1
    obtain ⟨d,hd,hg⟩ := step_factor (by omega : 1 < i-1) (Nat.sub_le i 1)
      hw hc hf hk he
    have hl := (Nat.mul_le_mul_right i (Nat.le_of_dvd hk hd)).trans hw
    exact mem_biUnion.mpr ⟨d,Nat.mem_divisors.mpr ⟨hd,hk.ne'⟩,
      mem_filter.mpr ⟨hm,step_power hr hg,hl⟩⟩
  exact (card_le_card hh).trans (card_biUnion_le_card_mul _ _ _
    (fun d hd => scaled_count (Nat.pos_of_mem_divisors hd)))

end A211384Rounding.LastFall

#print axioms A211384Rounding.LastFall.step_power
#print axioms A211384Rounding.LastFall.change_count
