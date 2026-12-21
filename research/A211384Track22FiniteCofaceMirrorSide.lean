import A211384Track22FiniteCofaceMirrorQuot

/-!
# Cancellation at a single deletion comes from incomparable earlier multipliers
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

def mirrorAllowance (b n : Nat) := Nat.lcmUpto b^(n.log2+1)

theorem mirror_account (b n t : Nat) :
    (mirrorAllowance b n).factorization t=mirrorLevy b t n :=
  joint_value_pow ..

theorem mirror_side (hp : IsPrime p) (hr : IsPrime r) (hne : r≠p) (hx : 0<x)
    (ht : IsPrime t) (hl : p*(p*x)≤n) (hh : r*(p*x)≤n)
    (hm : ¬MirrorClash (p*(p*x)) (r*(p*x)) b t) :
    (riseSideCost p p (r*x) x).factorization t≤2*mirrorLevy b t n := by
  have hp' := Nat.zero_lt_of_lt hp.large
  have hr' := Nat.zero_lt_of_lt hr.large
  have he := Nat.mul_pos hp' hx
  have ha := mirror_gcd_bound ht (Nat.mul_pos hp' he) (Nat.mul_pos hr' he) hl hh hm
  rw [Nat.gcd_mul_right,
    ((Nat.coprime_primes (prime_iff.mp hp) (prime_iff.mp hr)).mpr hne.symm).gcd_eq_one,
    Nat.one_mul,mirror_q_sum hp' he,mirror_q_sum hr' he] at ha
  have hd : riseSideCost p p (r*x) x∣Q p (p*x) :=
    Nat.dvd_trans (Nat.gcd_dvd_left ..) (residual_dvd ..)
  have hu : riseSideCost p p (r*x) x∣Q r (p*x)*Q r (p*x) := by
    rw [riseSideCost,Nat.mul_div_cancel _ hx]
    exact Nat.dvd_trans (Nat.gcd_dvd_right ..) (residual_dvd ..)
  have hv := rise_cost_positive (z:=r*x) hp' hp' hx
  have h₁ := joint_value_dvd hv (q_pos hp' he) hd t
  have h₂ := joint_value_dvd hv (Nat.mul_pos (q_pos hr' he) (q_pos hr' he)) hu t
  rw [joint_value_mul (q_pos hr' he) (q_pos hr' he)] at h₂
  omega

end A211384Rounding
#print axioms A211384Rounding.mirror_account
#print axioms A211384Rounding.mirror_side
