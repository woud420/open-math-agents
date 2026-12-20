import A211384Track22FiniteSquareBinaryHeightAsymptotic
import A211384Track22OriginSharpPeak
import A211384Track22HalvingJump

/-!
# Sharper price of a small slot count

Write j for the number of slots, m for the multiplier at the peak.
In the range 2≤j and 2(j+1)≤Y=a(z−1), the generic quadratic
coefficient 2 drops to 5/8. At a binary peak it drops to 1/2,
with Y replaced by Y+1.
-/
namespace A211384Rounding

variable {j m u r x y p q z : ℕ}

private theorem slot_sharp_raw (hj : 2≤j) (hy : 2*(j+1)≤y)
    (hu : m*u≤(j+1)*r) (hp : 0<m) (hq : 0<u)
    (hh : 4*j*u*y*(y+2)<(y+1+3*j)*r*x) :
    8*m*u^2*y<5*r^2*x := by
  have h₀ : 2*(j+1)*(y+1+3*j)≤5*j*(y+2) := by
    have ht := Nat.mul_le_mul_left (3*j-2) hy
    rw [Nat.sub_mul,Nat.sub_mul] at ht
    have hv := Nat.mul_le_mul_right (2*(j+1)) (by omega : 2≤3*j)
    have hw := Nat.mul_le_mul_right y (by omega : 2≤3*j)
    nlinarith
  have h₁ := Nat.mul_lt_mul_of_pos_left hh (Nat.mul_pos (by decide : 0<2) (Nat.mul_pos hp hq))
  have h₂ := Nat.mul_le_mul_right ((y+1+3*j)*r*x) (Nat.mul_le_mul_left 2 hu)
  have h₃ := Nat.mul_le_mul_right (r^2*x) h₀
  have h₄ : 8*m*u^2*y*(j*(y+2))<5*r^2*x*(j*(y+2)) := by
    linarith
  exact Nat.lt_of_mul_lt_mul_right h₄

private theorem slot_binary_raw (hj : 2≤j) (hy : 2*(j+1)≤y)
    (hu : m*u≤(j+1)*r) (hp : 0<m) (hq : 0<u)
    (hh : 4*j*u*(y+2)^2<(y+2+2*j)*r*x) :
    2*m*u^2*(y+1)<r^2*x := by
  have h₀ : (j+1)*(y+2+2*j)*(y+1)≤2*j*(y+2)^2 := by
    have ht : (j+1)*(y+2+2*j)≤2*j*(y+2)+4 := by
      have := Nat.mul_le_mul_left (j-1) hy
      rw [Nat.sub_mul,Nat.sub_mul,Nat.one_mul,Nat.one_mul] at this
      have := Nat.le_mul_of_pos_left y (by omega : 0<j)
      have := Nat.le_mul_of_pos_left (2*(j+1)) (by omega : 0<j)
      nlinarith
    have := Nat.mul_le_mul_right (y+1) ht
    have := Nat.mul_le_mul_right (y+2) hj
    linarith
  have h₁ := Nat.mul_lt_mul_of_pos_left hh (Nat.mul_pos (Nat.mul_pos hp hq)
    (by omega : 0<y+1))
  have h₂ := Nat.mul_le_mul_right ((y+1)*((y+2+2*j)*r*x)) hu
  have h₃ := Nat.mul_le_mul_right (r^2*x) h₀
  have h₄ : 2*m*u^2*(y+1)*(2*j*(y+2)^2)<r^2*x*(2*j*(y+2)^2) := by linarith
  exact Nat.lt_of_mul_lt_mul_right h₄

theorem Peak.slot_sharp (h : Peak p q z) (hz : 27≤z)
    (hs : (test p q z).oneSided (a (z-1)+2)) (hf : (test p q z).fits (a (z-1)+2))
    (hj : 2≤slots p q z) (hy : 2*(slots p q z+1)≤a (z-1)) :
    8*multiplier (p*q*z)*Q p z^2*a (z-1)<5*Q p (q*z)^2*modulus z := by
  have hp := h.pair.left.large
  have hq := h.pair.right.large
  rw [←(h.step_resets (by omega) (by omega) hs hf).1]
  exact slot_sharp_raw hj hy (h.crossing (by omega)).loss_slots (mul_pos_of_step
    (Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega))) (q_pos (by omega) (by omega))
    (h.price hz hs hf hj)

theorem Peak.slot_paid (h : Peak p q z) (hz : 27≤z)
    (hs : (test p q z).oneSided (a (z-1)+2)) (hf : (test p q z).fits (a (z-1)+2))
    (hj : 2≤slots p q z) (hy : 2*(slots p q z+1)≤a (z-1)) (hl : RowPaid p q z) :
    2*multiplier (p*q*z)*Q p z^2*(a (z-1)+1)<Q p (q*z)^2*modulus z := by
  have hp := h.pair.left.large
  have hq := h.pair.right.large
  rw [←(h.step_resets (by omega) (by omega) hs hf).1]
  exact slot_binary_raw hj hy (h.crossing (by omega)).loss_slots (mul_pos_of_step
    (Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega))) (q_pos (by omega) (by omega))
    (h.sharp hz hs hf hj hl)

end A211384Rounding
#print axioms A211384Rounding.Peak.slot_sharp
#print axioms A211384Rounding.Peak.slot_paid
