import A211384Track22FiniteSquareSlotHalf

/-!
# The exact slot remainder controls the jump

Keep the true gcd in the tangent estimate instead of rounding the
ratio up to the next available slot. Here j stands for T, the occupied
portion of the top grid, and b is the proposed sequence height.
-/
namespace A211384Rounding

variable {j g k y b r h x A U W : ℕ}

theorem exact_tangent (ha : g*b≤2*j*y) (hb : j*y≤g*b) (hu : A≤U*b) :
    g*A*U*b^2≤j*U^2*b^2*y+(g*b-j*y)*A^2 := by
  obtain ⟨t,ht⟩ := Nat.exists_eq_add_of_le hu
  have h₁ := Nat.mul_le_mul_right (A*t) ha
  have h₂ := Nat.mul_le_mul_left (j*y) (Nat.zero_le (t^2))
  have h₃ := congrArg (fun v => v*A^2) (Nat.sub_add_cancel hb)
  rw [Nat.mul_assoc j,←Nat.mul_pow U,show g*A*U*b^2=g*A*(U*b)*b by ring,ht]
  linarith

theorem exact_tangent_cost (ha : g*b≤2*j*y) (hb : j*y≤g*b) (hu : A<U*b)
    (hp : 0<U) (hf : j*U*A^2+j*U*y*W<g*A*W) :
    j*U^2*b^2<(g*b-j*y)*W := by
  have hs := Nat.mul_le_mul_right W (exact_tangent ha hb (Nat.le_of_lt hu))
  have hh := Nat.mul_lt_mul_of_pos_right hf (Nat.mul_pos hp
    (Nat.pow_pos (Nat.pos_of_mul_pos_left (Nat.lt_of_le_of_lt (Nat.zero_le _) hu)) (n:=2)))
  apply Nat.lt_of_mul_lt_mul_right (a:=A^2)
  linarith

theorem exact_tangent_price {d : ℕ} (ha : g*b≤2*j*y) (hb : j*y≤g*b)
    (hu : A<U*b) (hk : 2*k≤U) (hr : r=d*h) (he : k=g*d)
    (hf : j*U*A^2+j*U*y*((U-k)*r*x)<g*A*((U-k)*r*x)) :
    4*j*g*b^2<(g*b-j*y)*h*x := by
  have hs := exact_tangent_cost ha hb hu
    (Nat.pos_of_mul_pos_right (Nat.lt_of_le_of_lt (Nat.zero_le _) hu)) hf
  have ht := Nat.mul_le_mul_right (b^2) (Nat.mul_le_mul_left j (price_square hk))
  apply Nat.lt_of_mul_lt_mul_right (a:=d*(U-k))
  rw [hr] at hs
  rw [he] at *
  linarith

end A211384Rounding
#print axioms A211384Rounding.exact_tangent_price
