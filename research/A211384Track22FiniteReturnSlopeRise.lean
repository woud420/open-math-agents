import A211384Track22FiniteReturnSlopeJoint

/-!
# An intervening greedy step must pay a rise at any covered pitch
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

/-- A strict rise needs either an uncovered pitch or an intervening step
exceeding the amount paid by the preceding quotient. -/
theorem return_slope_rise (hi : 2≤ i) (hh : Q 2 i<Q 2 (i+1))
    (ht : K 2 (i+1)∣Q 2 i) :
    Q 2 i*(a (i+1)-a i) ≤ a (2*i+1)-a (2*i) ∧
      Q 2 i*(a (i+1)-a i) ≤ modulus (2*i+1) := by
  have hx : Q 2 i*a (i+1)≤a (2*i+1) := by
    by_contra! hg
    have hp := pitch_pos (by decide : 1<2) (by omega : 0< i+1)
    have hu := (after_spec (u:=a (2*i+1)) (Nat.mul_pos hp (positive (by omega)))).2.2
      _ (Nat.mul_dvd_mul_right ht (a (i+1)))
    have hv := Nat.mul_lt_mul_of_pos_right hh (positive (by omega : 0< i+1))
    rw [quotient_formula (by decide) (by omega : 3≤ i+1),Nat.mul_assoc] at hv
    rw [show 2*(i+1)-1=2*i+1 by omega] at hv
    exact Nat.not_le_of_lt hv (by rw [Nat.succ_mul]; exact hu.mp hg)
  rw [Nat.mul_sub,quot]
  have hw := step_le (by omega : 3≤2*i+1)
  rw [Nat.add_sub_cancel] at hw
  omega

theorem return_slope_small (hi : 2≤ i) (hh : Q 2 i≤Q 2 (i+1))
    (ht : K 2 (i+1)∣Q 2 i) (hp : IsPrime (2*i+1)) :
    Q 2 i=Q 2 (i+1) := by
  apply Nat.le_antisymm hh
  apply Nat.le_of_not_gt
  intro he
  have hq := (return_slope_rise hi he ht).1
  rw [prime_step hp (by omega),Nat.add_sub_cancel,Nat.add_sub_cancel_left] at hq
  have hv : 1<Q 2 i := by
    apply Nat.lt_of_mul_lt_mul_right (a:=a i)
    rw [Nat.one_mul,quot]
    have ht := gap (by omega : i≤2*i)
    omega
  have hu := gap (show i≤ i+1 by omega)
  have := Nat.le_mul_of_pos_right (Q 2 i) (by omega : 0<a (i+1)-a i)
  omega

end A211384Rounding
#print axioms A211384Rounding.return_slope_rise
#print axioms A211384Rounding.return_slope_small
