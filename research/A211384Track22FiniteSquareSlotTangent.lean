import A211384Track22FiniteSquareSlotCredit

/-!
# A tangent bound with two units of credit
-/
namespace A211384Rounding

variable {j m u k r x y p q z A B U D R X L W : ℕ}

private theorem slot_cancel (hl : j*L*y≤j*(A*B)+2*L) (hp : 0<A)
    (ha : j*(U*((U-k)*B+A*D))<(j+1)*(L*(U-k)))
    (hb : L≤R*D*X) :
    j*U*A^2+U*(j*y-2)*((U-k)*R*X)<(j+1)*A*((U-k)*R*X) := by
  have hl' : (j*y-2)*L≤j*(A*B) := by
    rw [Nat.sub_mul]
    exact Nat.sub_le_of_le_add (by linarith)
  apply Nat.lt_of_mul_lt_mul_right (a:=D)
  have ht := Nat.mul_lt_mul_of_pos_right ha hp
  have he : j*U*A^2*D+U*(j*y-2)*((U-k)*L)<(j+1)*A*((U-k)*L) := by
    have := Nat.mul_le_mul_left (U*(U-k)) hl'
    linarith
  have hv : U*(j*y-2)<(j+1)*A := Nat.lt_of_mul_lt_mul_right (Nat.lt_of_le_of_lt
    (Nat.le_add_left ..) he)
  obtain ⟨b,hb'⟩ := Nat.exists_eq_add_of_le hb
  have hh := Nat.add_lt_add_of_lt_of_le he (Nat.mul_le_mul_right ((U-k)*b) (Nat.le_of_lt hv))
  have h₂ := congrArg (fun a=>U*(j*y-2)*(U-k)*a) hb'
  have h₃ := congrArg (fun a=>(j+1)*A*(U-k)*a) hb'

  linarith

private theorem slot_tangent (hy : 20≤y) (hj : 2≤j) (hu : A≤U*(y+2)) :
    (j+1)*A*U*(y+2)^2≤
      (j*y-2)*U^2*(y+2)^2+(y+4+2*j)*A^2 := by
  obtain ⟨d,hd⟩ := Nat.exists_eq_add_of_le hu
  have h₀ := Nat.mul_le_mul (by omega : 2≤j) hy
  have h₁ : (j+1)*(y+2)≤2*(j*y-2) := by
    have := Nat.sub_add_cancel (by omega : 2≤j*y)
    nlinarith
  have h₂ := Nat.mul_le_mul_right (A*d) h₁
  have h₃ := Nat.mul_le_mul_left (j*y-2) (Nat.zero_le (d^2))
  have h₄ := congrArg (fun t=>A^2*t) (Nat.sub_add_cancel (by omega : 2≤j*y))

  rw [Nat.mul_assoc (j*y-2),←Nat.mul_pow U,show (j+1)*A*U*(y+2)^2=
    (j+1)*A*(U*(y+2))*(y+2) by ring,hd]
  linarith

theorem slot_credit_bound (hy : 20≤y) (hj : 2≤j)
    (hu : A≤U*(y+2)) (hp : 0<U)
    (ha : j*U*A^2+U*(j*y-2)*W<(j+1)*A*W) :
    j*U^2*(y+2)^2<(y+4+2*j)*W := by
  have hs := Nat.mul_le_mul_right W (slot_tangent hy hj hu)
  have hh := Nat.mul_lt_mul_of_pos_right ha (Nat.mul_pos hp
    (Nat.pow_pos (by omega : 0<y+2) (n:=2)))
  apply Nat.lt_of_mul_lt_mul_right (a:=A^2)
  linarith

end A211384Rounding
#print axioms A211384Rounding.slot_credit_bound
