import A211384Track22JointFixedTwentyPair

/-!
# Folding the middle quotient at twenty-three into a single final third
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}

theorem Prior.fixed_high_23 (h : Prior n) (hy : 10000≤y) (hz : 10*y≤z)
    (hu : 2*z≤23*y) (hn : 46*y<n)
    (hc : Q 2 y≤b) (hf : Q 2 z≤b) (hg : Q 2 (23*y)≤b) :
    a (8*y)*a z≤b^3*a (23*y)*a y := by
  have ha := Nat.mul_le_mul_right (a y) hc
  have hb := Nat.mul_le_mul_right (a z) hf
  have hh := Nat.mul_le_mul_right (a (23*y)) hg
  rw [quot] at ha hb hh
  have h₁ := h.product (by decide : 0<2) (by decide : 0<5)
    (by omega : 1<2*y) (.inr (by decide)) (by omega)
  have h₂ := h.product (by decide : 0<3) (by decide : 0<3)
    (by omega : 1<4*y) (.inl (by decide)) (by omega)
  have h₃ : a (4*y)*a (8*y)≤b*a z*(b*a y) := by
    apply Nat.le_trans (Nat.mul_le_mul (term_mono (by omega : 4*y≤2*(2*y)))
      (term_mono (by omega : 8*y≤5*(2*y))))
    exact Nat.le_trans h₁ (Nat.mul_le_mul
      (Nat.le_trans (term_mono (by omega : 2*(5*(2*y))≤2*z)) hb) ha)
  have h₄ : a z*a z≤b*a (23*y)*a (4*y) := by
    apply Nat.le_trans (Nat.mul_le_mul (term_mono (by omega : z≤3*(4*y)))
      (term_mono (by omega : z≤3*(4*y))))
    exact Nat.le_trans h₂ (Nat.mul_le_mul_right _ (Nat.le_trans (term_mono (by omega)) hh))
  have h₅ := Nat.mul_le_mul_right (a (8*y)) h₄
  rw [Nat.mul_assoc _ (a (4*y))] at h₅
  have h₆ := Nat.le_trans h₅ (Nat.mul_le_mul_left _ h₃)
  apply Nat.le_of_mul_le_mul_right _ (positive (by omega : 0<z))
  rw [Nat.pow_succ b 2,Nat.pow_two]
  apply Nat.le_trans (Nat.le_of_eq (by ac_rfl : a (8*y)*a z*a z=a z*a z*a (8*y)))
  exact Nat.le_trans h₆ (Nat.le_of_eq (by ac_rfl))

theorem Prior.fixed_low_23 (h : Prior n) (hy : 10000≤y) (hz : z≤10*y)
    (hn : 46*y<n) (hc : Q 2 y≤b) (hg : Q 2 (23*y)≤b) :
    a (8*y)*a z≤b^3*a (23*y)*a y := by
  have ha := Nat.mul_le_mul_right (a y) hc
  have hh := Nat.mul_le_mul_right (a (23*y)) hg
  have hb := Nat.lt_of_lt_of_le (q_pos (by decide : 0<2) (by omega : 0<y)) hc
  rw [quot] at ha hh
  have h₁ := h.product (by decide : 0<4) (by decide : 0<5)
    (by omega : 1<2*y) (.inr (by decide)) (by omega)
  apply Nat.le_trans (Nat.mul_le_mul (term_mono (by omega : 8*y≤4*(2*y)))
    (term_mono (by omega : z≤5*(2*y))))
  apply Nat.le_trans h₁
  apply Nat.le_trans (Nat.mul_le_mul (Nat.le_trans (term_mono (by omega)) hh) ha)
  rw [Nat.mul_mul_mul_comm,←Nat.pow_two,Nat.mul_assoc (b^3)]
  exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right hb (by decide))

theorem Prior.fixed_middle_23 (h : Prior n) (hy : 10000≤y)
    (hz : 6*y+100≤z) (hu : 2*z+100≤23*y) (ht : 46*z+100≤t) (hn : 2*t<n)
    (hc : Q 2 y≤b) (hf : Q 2 z≤b) (hg : Q 2 (23*y)≤b)
    (hi : Q 2 (23*z)≤b) (hj : Q 2 t≤b) :
    Q 23 y≤b^6*Q 3 ((t+2)/3) := by
  have h₀ : a (8*y)*a z≤b^3*a (23*y)*a y := by
    rcases Nat.le_total z (10*y) with hl|hl
    · exact h.fixed_low_23 hy hl (by omega) hc hg
    exact h.fixed_high_23 hy hl (by omega) (by omega) hc hf hg
  have h₁ := h.product (by decide : 0<3) (by decide : 0<3)
    (by omega : 1<8*y) (.inl (by decide)) (by omega)
  have h₂ := h.fixed_route (by omega : 1<2*z) (by omega : 10000≤23*z)
    (by omega : 2*(23*z)+100≤t) hn hi hj (by decide : 0<7) (by decide : 0<3)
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
#print axioms A211384Rounding.Prior.fixed_high_23
#print axioms A211384Rounding.Prior.fixed_low_23
#print axioms A211384Rounding.Prior.fixed_middle_23
