import A211384Track22FiniteReturnBandResult
import A211384Track22FiniteReturnTieSteps

/-!
# The surviving denominator along the divisors of the preceding row
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

/-- The part of the initial quotient still required after a stretch by `i`. -/
def returnTrace (q i : Nat) := residual (Q 2 q) (Q i q)

theorem return_trace_dvd (hq : 1<q) (hi : 0< i) :
    returnTrace q i ∣ Q 2 (q*i) := by
  apply (residual_spec (q_pos (by decide : 0<2) (by omega : 0<q))).mpr
  rw [Nat.mul_comm q i,←q_mul hi (by omega),Nat.mul_comm 2 i,
    q_mul (by decide : 0<2) (by omega)]
  exact Nat.dvd_mul_left ..

theorem return_trace_descends (hq : 1<q) (hi : i∣j) :
    returnTrace q j ∣ returnTrace q i := by
  have hp := q_pos (by decide : 0<2) (by omega : 0<q)
  apply (residual_spec hp).mpr
  have hd : Q i q ∣ Q j q := by
    apply Nat.dvd_of_mul_dvd_mul_right (positive (by omega : 0<q))
    rw [quot,quot]
    exact divides (Nat.mul_dvd_mul_right hi q)
  exact Nat.dvd_trans ((residual_spec hp).mp (dvd_refl _ : returnTrace q i ∣ returnTrace q i))
    (Nat.mul_dvd_mul_left _ hd)

theorem return_trace_positive (hq : 1<q) (i : Nat) :
    0<returnTrace q i :=
  Nat.pos_of_dvd_of_pos (residual_dvd ..) (q_pos (by decide) (by omega))

theorem return_trace_gap (hq : 1<q) (hi : 0< i) (hj : 0<j) (hd : i∣j) :
    returnTrace q j ∣ Q 2 (q*j)-Q 2 (q*i) :=
  Nat.dvd_sub (return_trace_dvd hq hj)
    (Nat.dvd_trans (return_trace_descends hq hd) (return_trace_dvd hq hi))

theorem return_trace_bill (hq : 1<q) :
    Nat.gcd (Q 2 q) (Q z (q-1)) ∣ returnTrace q (z-1)*tieGap q z := by
  have hp := q_pos (by decide : 0<2) (by omega : 0<q)
  have hd := (residual_spec hp).mp (dvd_refl _ : returnTrace q (z-1) ∣ returnTrace q (z-1))
  rw [tieGap,Nat.mul_sub]
  exact Nat.dvd_sub (Nat.dvd_mul_left_of_dvd (Nat.gcd_dvd_right ..) _)
    (Nat.dvd_trans (Nat.gcd_dvd_left ..) hd)

end A211384Rounding
#print axioms A211384Rounding.return_trace_dvd
#print axioms A211384Rounding.return_trace_descends
#print axioms A211384Rounding.return_trace_positive
#print axioms A211384Rounding.return_trace_gap
#print axioms A211384Rounding.return_trace_bill
