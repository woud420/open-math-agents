import A211384Track22FiniteSquareSlotProduct

/-!
# A fourfold improvement to the quadratic small-slot test
-/
namespace A211384Rounding

variable {j m k u r x y p q z : ℕ}

private theorem credit_factor (hj : 2≤j) (hy : 2*(j+1)≤y) :
    (j+1)*(y+4+2*j)*y≤2*j*(y+2)^2 := by
  obtain ⟨b,rfl⟩ := Nat.exists_eq_add_of_le hy
  obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le hj
  linarith [Nat.zero_le (t^2), Nat.zero_le (t^2*b), Nat.zero_le (t*b), Nat.zero_le (t*b^2),
    Nat.zero_le (b^2)]

private theorem slot_uniform_raw (hj : 2≤j) (hy : 2*(j+1)≤y)
    (hu : m*u≤(j+1)*r) (hp : 0<m) (hq : 0<u)
    (hh : 4*j*u*(y+2)^2<(y+4+2*j)*r*x) :
    2*m*u^2*y<r^2*x := by
  have h₁ := Nat.mul_lt_mul_of_pos_left hh (Nat.mul_pos (Nat.mul_pos hp hq) (by omega : 0<y))
  have h₂ := Nat.mul_le_mul_right (y*((y+4+2*j)*r*x)) hu
  have h₃ := Nat.mul_le_mul_right (r^2*x) (credit_factor hj hy)
  have h₄ : 2*m*u^2*y*(2*j*(y+2)^2)<r^2*x*(2*j*(y+2)^2) := by linarith
  exact Nat.lt_of_mul_lt_mul_right h₄

theorem Peak.slot_uniform (h : Peak p q z) (hz : 27≤z)
    (hs : (test p q z).oneSided (a (z-1)+2)) (hf : (test p q z).fits (a (z-1)+2))
    (hj : 2≤slots p q z) (hy : 2*(slots p q z+1)≤a (z-1)) :
    2*multiplier (p*q*z)*Q p z^2*a (z-1)<Q p (q*z)^2*modulus z := by
  have hp := h.pair.left.large
  have hq := h.pair.right.large
  rw [←(h.step_resets (by omega) (by omega) hs hf).1]
  exact slot_uniform_raw hj hy (h.crossing (by omega)).loss_slots (mul_pos_of_step
    (Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega))) (q_pos (by omega) (by omega))
    (h.credit_price hz hs hf hj (h.slot_credit hz hs hf hj hy))

theorem Peak.slot_uniform_cubic (h : Peak p q z) (hz : 27≤z)
    (hs : (test p q z).oneSided (a (z-1)+2)) (hf : (test p q z).fits (a (z-1)+2))
    (hj : 2≤slots p q z) (hy : 2*(slots p q z+1)≤a (z-1))
    (hk : 0<k) (hh : k*a z≤Q p (q*z)*a (z-1)) :
    2*k*multiplier (p*q*z)*Q p z^2<Q p (q*z)^3 := by
  have ht := Nat.mul_lt_mul_of_pos_left (h.slot_uniform hz hs hf hj hy) hk
  rw [←(h.step_resets (by omega) (by omega) hs hf).1,Nat.mul_left_comm k] at ht
  apply Nat.lt_of_mul_lt_mul_right (a:=a (z-1))
  have := Nat.mul_le_mul_left (Q p (q*z)^2) hh
  linarith

end A211384Rounding
#print axioms A211384Rounding.Peak.slot_uniform
#print axioms A211384Rounding.Peak.slot_uniform_cubic
