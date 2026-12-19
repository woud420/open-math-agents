import A211384Track22JointFixedPlan

/-!
# Short gaps at multiplier twenty-three
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}

theorem fixed_plan_23 : FixedPlan 23 17 := by
  apply fixed_plan_of_middle twentyThreePrime (by decide) (by decide) (by decide)
  intro n y z t b h hy hz hu ht hn hc hg hf hi hj _
  have h₀ : a (8*y)*a z≤b^3*a (23*y)*a y := by
    rcases Nat.le_total z (10*y) with hl|hl
    · exact h.fixed_low_23 hy hl (by omega) hc hg
    exact h.fixed_high_23 hy hl (by omega) (by omega) hc hf hg
  have h₁ := h.product (by decide : 0<3) (by decide : 0<3)
    (by omega : 1<8*y) (.inl (by decide)) (by omega)
  have h₂ := h.fixed_route (by omega : 1<2*z) (by omega : 10000≤23*z)
    (by omega : 2*(23*z)+100≤t) (by omega) hi hj (by decide : 0<7) (by decide : 0<3)
    (.inl (by decide)) (by omega) (by omega)
  have h₃ := Nat.mul_le_mul h₂ (Nat.mul_le_mul_right (a z) hf)
  rw [quot,quot] at h₃
  have h₄ := Nat.le_trans (Nat.mul_le_mul (term_mono (by omega : 23*y≤3*(8*y)))
    (term_mono (by omega : 23*y≤3*(8*y)))) (Nat.le_trans h₁
      (Nat.mul_le_mul_right _ (Nat.le_trans (term_mono (by omega)) h₃)))
  have h₅ := Nat.mul_le_mul_right (a z) h₄
  rw [Nat.mul_assoc _ (a (8*y))] at h₅
  have h₆ := Nat.le_trans h₅ (Nat.mul_le_mul_left _ h₀)
  apply Nat.le_of_mul_le_mul_right _ (positive (by omega : 0<y))
  rw [quot]
  apply Nat.le_of_mul_le_mul_right _ (Nat.mul_pos (positive (by omega : 0<23*y))
    (positive (by omega : 0<z)))
  rw [←Nat.mul_assoc (a (23*y)),show 6=(2+1+3:Nat) by decide,Nat.pow_add,Nat.pow_add,Nat.pow_one]
  rw [Nat.pow_succ b 2] at h₆
  exact Nat.le_trans h₆ (Nat.le_of_eq (by ac_rfl))

end A211384Rounding
#print axioms A211384Rounding.fixed_plan_23
