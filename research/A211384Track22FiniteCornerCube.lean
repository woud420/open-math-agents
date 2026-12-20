import A211384Track22FiniteCornerOdd

/-!
# Three copies of a term via two odd multipliers
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem Prior.corner_cube (h : Prior n) (hx : 1<x) (hj : 0<j) (hk : 0<k)
    (ho : ¬2∣k) (he : ¬2∣j) (hn : k*(k*(j*x))<n) (hl : j*(k*(j*x))<n) :
    a (k*(j*x))^3≤a (k*(k*(j*x)))*a (j*(k*(j*x)))*a x := by
  have hm := Nat.le_mul_of_pos_left (j*x) hk
  have ht := Nat.le_mul_of_pos_left (k*(j*x)) hk
  have hu := h.product hk hj hx (.inl ho) (by omega)
  have h₁ := h.product hk hk (Nat.lt_of_lt_of_le hx (Nat.le_mul_of_pos_left x hj)) (.inl ho) hn
  rw [Nat.mul_left_comm k j x] at hl
  have h₂ := h.product hj hj (Nat.lt_of_lt_of_le hx (Nat.le_mul_of_pos_left x hk)) (.inl he) hl
  simp only [Nat.mul_left_comm j k x] at h₂
  have hi := Nat.mul_le_mul (Nat.mul_le_mul h₁ h₂) hu
  apply Nat.le_of_mul_le_mul_right _ (positive (Nat.mul_pos hk (Nat.mul_pos hj (by omega : 0<x))))
  apply Nat.le_of_mul_le_mul_right _ (Nat.mul_pos (positive (Nat.mul_pos hj (by omega : 0<x)))
    (positive (Nat.mul_pos hk (by omega : 0<x))))
  rw [Nat.pow_succ,Nat.pow_two]
  exact Nat.le_trans (Nat.le_of_eq (by ac_rfl)) (Nat.le_trans hi (Nat.le_of_eq (by ac_rfl)))

end A211384Rounding
#print axioms A211384Rounding.Prior.corner_cube
