import A211384Track22FiniteJointLossInside
import A211384Track22FiniteCornerRiseDescent

/-!
# The exact weighted cost of moving one prime deletion to the bottom of its power
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

def jointSlide (r x : Nat) : Nat → Nat
  | 0 => 1
  | n+1 => lossDiv r r (r^n*x)^(n+1)*jointSlide r x n

theorem joint_slide_pos (hr : 0<r) (hx : 0<x) : 0<jointSlide r x n := by
  induction n with
  | zero => exact Nat.zero_lt_one
  | succ n ih =>
    exact Nat.mul_pos (Nat.pow_pos (loss_pos hr (Nat.mul_pos (Nat.pow_pos hr) hx))) ih

theorem joint_slide_dvd (hr : 0<r) (hx : 0<x) (n : Nat) :
    Q (r^n) x∣Q r (r^n*x)^n*jointSlide r x n := by
  induction n with
  | zero =>
    rw [Nat.pow_zero,Nat.pow_zero,jointSlide,Q,Nat.one_mul,Nat.div_self (positive hx)]
  | succ n ih =>
    have hu := Nat.mul_pos (Nat.pow_pos (n:=n) hr) hx
    have hv := (residual_spec (q_pos hr hu)).mp
      (Nat.dvd_refl (lossDiv r r (r^n*x)))
    rw [Nat.pow_succ',q_mul (Nat.pow_pos hr) hx,Nat.mul_assoc,jointSlide]
    apply Nat.dvd_trans (Nat.mul_dvd_mul_left _ ih)
    rw [←Nat.mul_assoc,←Nat.pow_succ',←Nat.mul_assoc,Nat.mul_comm (_ ^ _) (_ ^ _),←Nat.mul_pow]
    exact Nat.mul_dvd_mul_right (pow_dvd_pow_of_dvd hv _) _

theorem joint_slide_value (hr : 0<r) (hx : 0<x) (hy : y=r^(n+1)*x)
    (ht : ¬t∣Q r (r^n*x)) :
    (a y).factorization t≤(jointSlide r x n).factorization t+(a x).factorization t := by
  have hw := Nat.mul_pos (Nat.pow_pos (n:=n) hr) hx
  have hh := q_pos hr hw
  have hs := joint_slide_pos (n:=n) hr hx
  have hv : a y∣Q r (r^n*x)^(n+1)*(jointSlide r x n*a x) := by
    rw [hy,Nat.pow_succ',Nat.mul_assoc,←quot r (r^n*x),←quot (r^n) x,
      Nat.pow_succ',Nat.mul_assoc]
    apply Nat.mul_dvd_mul_left
    rw [←Nat.mul_assoc]
    exact Nat.mul_dvd_mul_right (joint_slide_dvd hr hx n) _
  have hl := joint_value_dvd (positive (by rw [hy];exact Nat.mul_pos (Nat.pow_pos hr) hx))
    (Nat.mul_pos (Nat.pow_pos hh) (Nat.mul_pos hs (positive hx))) hv t
  rwa [joint_value_mul (Nat.pow_pos hh) (Nat.mul_pos hs (positive hx)),
    joint_value_mul hs (positive hx),joint_value_pow,Nat.factorization_eq_zero_of_not_dvd ht,
    Nat.mul_zero,Nat.zero_add] at hl

end A211384Rounding
#print axioms A211384Rounding.joint_slide_pos
#print axioms A211384Rounding.joint_slide_dvd
#print axioms A211384Rounding.joint_slide_value
