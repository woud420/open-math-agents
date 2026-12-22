import A211384Track22ActualScale

/-!
# Reducing a lost product comparison to two bounded ratios
-/

namespace A211384Rounding.LastFall

variable {n p q z x y i j u v t b d c k l r s w : ℕ}

/-- The upper product index is allowed to be any n at least ⌊xy/z⌋. -/
structure Tilt (n z x y : ℕ) : Prop where
  base : 1 < z
  left : 2*z ≤ x
  right : 3*z ≤ y
  fit : x*y < (n+1)*z
  loss : a n*a z < a x*a y

theorem Tilt.floor (h : Tilt n z x y) : 6*z ≤ n ∧ 3*x ≤ n ∧ 2*y ≤ n := by
  have hz := h.base
  have hx := h.left
  have hy := h.right
  have h₁ := (Nat.mul_le_mul_left x hy).trans_lt h.fit
  have h₂ := (Nat.mul_le_mul_right y hx).trans_lt h.fit
  rw [←Nat.mul_assoc,Nat.mul_comm x 3] at h₁
  rw [Nat.mul_right_comm 2 z y] at h₂
  have := Nat.lt_of_mul_lt_mul_right h₁
  have := Nat.lt_of_mul_lt_mul_right h₂
  omega

theorem Tilt.split_left (h : Tilt n z x y) (hx : 4*z ≤ x) :
    Tilt (2*y) z (2*z) y ∨ Tilt n (2*z) x (2*y) := by
  have hz := h.base
  have hy := h.right
  rcases lt_or_ge (a (2*y)*a z) (a (2*z)*a y) with ht|ht
  · refine .inl ⟨hz,le_rfl,hy,?_,ht⟩
    rw [Nat.mul_right_comm 2 z y,Nat.add_mul,Nat.one_mul]
    omega
  refine .inr ⟨by omega,by omega,by omega,?_,?_⟩
  · rw [Nat.mul_left_comm,Nat.mul_left_comm (n+1)]
    exact Nat.mul_lt_mul_of_pos_left h.fit (by decide)
  have hl := Nat.mul_lt_mul_of_pos_left h.loss (positive (by omega : 0 < 2*z))
  rw [Nat.mul_left_comm,Nat.mul_left_comm (a (2*z)) (a x)] at hl
  have hh := hl.trans_le (Nat.mul_le_mul_left _ ht)
  rw [←Nat.mul_assoc,←Nat.mul_assoc] at hh
  exact Nat.lt_of_mul_lt_mul_right hh

theorem Tilt.split_right (h : Tilt n z x y) (hy : 9*z ≤ y) :
    Tilt (3*x) z x (3*z) ∨ Tilt n (3*z) (3*x) y := by
  have hz := h.base
  have hx := h.left
  rcases lt_or_ge (a (3*x)*a z) (a x*a (3*z)) with ht|ht
  · refine .inl ⟨hz,hx,le_rfl,?_,ht⟩
    rw [Nat.mul_left_comm,←Nat.mul_assoc,Nat.add_mul,Nat.one_mul]
    omega
  refine .inr ⟨by omega,by omega,by omega,?_,?_⟩
  · rw [Nat.mul_assoc,Nat.mul_left_comm (n+1)]
    exact Nat.mul_lt_mul_of_pos_left h.fit (by decide)
  have hl := Nat.mul_lt_mul_of_pos_left h.loss (positive (by omega : 0 < 3*z))
  rw [Nat.mul_left_comm,Nat.mul_comm (a x),Nat.mul_left_comm (a (3*z)) (a y),
    Nat.mul_comm (a (3*z)) (a x)] at hl
  have hh := hl.trans_le (Nat.mul_le_mul_left _ ht)
  rw [←Nat.mul_assoc,←Nat.mul_assoc,Nat.mul_comm (a y)] at hh
  exact Nat.lt_of_mul_lt_mul_right hh

end A211384Rounding.LastFall

#print axioms A211384Rounding.LastFall.Tilt.floor
#print axioms A211384Rounding.LastFall.Tilt.split_left
#print axioms A211384Rounding.LastFall.Tilt.split_right
