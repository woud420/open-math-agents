import A211384OddTripleJoint

/-!
# Coupling the two quotients using the gcd before and after dilation
-/

namespace A211384OddTriple

open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1
open A211384ABC A211384Greedy A211384Global A211384Edge A211384Prong
open A211384Drop A211384Short
set_option maxHeartbeats 3000000

variable {p q r n u v R k b : ℕ}

def shared (p q r : ℕ) := (mult p r).gcd (mult q r)

def covered (p q r : ℕ) := (mult 2 r).gcd ((mult p r).lcm (mult q r))

theorem cross_mul (hr : 0 < r) (k p : ℕ) :
    mult k (p*r)*mult p r = mult p (k*r)*mult k r := by
  apply Nat.eq_of_mul_eq_mul_right (pos _ hr)
  rw [mul_assoc,←mult_eq p,←mult_eq k,mul_assoc,←mult_eq k,←mult_eq p,mul_left_comm]

theorem double_cover (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (ha : a (2*(p*q*r)) = R*M (p*q*r)) :
    mult 2 r ∣ R*part p q r*covered p q r := by
  have hh := term_dvd (Nat.mul_dvd_mul_left 2 (dvd_mul_left r (p*q)))
  rw [mult_eq 2 r,ha,part_eq hp hq hr, mult_eq p r,mult_eq q r,Nat.lcm_mul_right,
      ←mul_assoc,←mul_assoc] at hh
  have hd := Nat.dvd_of_mul_dvd_mul_right (pos _ hr.pos) hh
  rw [mul_comm (R * part p q r)] at hd
  have ht : 0 < mult 2 r := (show 0<2 by decide).trans_le (mult_lower hr.pos 2)
  have he := Nat.mul_dvd_mul_left (covered p q r) ((lift_iff ht).mp hd)
  rw [mul_comm (R*part p q r)]
  unfold covered missing at *
  rwa [Nat.mul_div_cancel' (Nat.gcd_dvd_left ..)] at he

theorem coupled (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (ha : a (2*(p*q*r)) = R*M (p*q*r)) :
    mult 2 (p*r)*mult 2 (q*r)*shared p q r ∣
      R*part p q r*mult 2 r*shared p q (2*r) := by
  let x := mult p r
  let y := mult q r
  let X := mult p (2*r)
  let Y := mult q (2*r)
  let t := mult 2 r
  let u := mult 2 (p*r)
  let v := mult 2 (q*r)
  have hu : 0<x := hp.pos.trans_le (mult_lower hr.pos p)
  have hv : 0<y := hq.pos.trans_le (mult_lower hr.pos q)
  have hc : t*(X.lcm Y) ∣ R*part p q r*(x.lcm y) := by
    have h₀ := term_dvd (Nat.mul_dvd_mul_left 2 (show p*r ∣ p*q*r by
      rw [mul_comm p q,mul_assoc];exact dvd_mul_left ..))
    have h₁ := term_dvd (Nat.mul_dvd_mul_left 2 (show q*r ∣ p*q*r by
      rw [mul_assoc];exact dvd_mul_left ..))
    have h₂ := Nat.lcm_dvd h₀ h₁
    rw [mul_left_comm 2 p r,mul_left_comm 2 q r,mult_eq p (2*r),mult_eq q (2*r),
      Nat.lcm_mul_right,ha,part_eq hp hq hr,mult_eq p r,mult_eq q r,Nat.lcm_mul_right,
      mult_eq 2 r,←mul_assoc,←mul_assoc,←mul_assoc] at h₂
    rw [mul_comm t]
    exact Nat.dvd_of_mul_dvd_mul_right (pos _ hr.pos) h₂
  apply Nat.dvd_of_mul_dvd_mul_right (Nat.lcm_pos hu hv)
  change u*v*x.gcd y * x.lcm y ∣ R*part p q r*t*X.gcd Y * x.lcm y
  calc
    u*v*x.gcd y * x.lcm y = (u*x)*(v*y) := by rw [mul_assoc,Nat.gcd_mul_lcm];ring
    _ = (X*t)*(Y*t) := by rw [show u*x=X*t from cross_mul hr.pos 2 p,
        show v*y=Y*t from cross_mul hr.pos 2 q]
    _ = t*(X.lcm Y)*(t*X.gcd Y) := by
      rw [show t*(X.lcm Y)*(t*X.gcd Y) = (X.gcd Y*X.lcm Y)*(t*t) by ring,Nat.gcd_mul_lcm];ring
    _ ∣ R*part p q r*(x.lcm y)*(t*X.gcd Y) := Nat.mul_dvd_mul_right hc _
    _ = _ := by ring

theorem common_bound (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (ha : a (2*(p*q*r)) = R*M (p*q*r)) :
    mult 2 (p*r)*mult 2 (q*r)*shared p q r ∣
      (R*part p q r)^2 * covered p q r * shared p q (2*r) := by
  apply (coupled hp hq hr ha).trans
  rw [sq,mul_assoc (R*part p q r) (R*part p q r)]
  exact Nat.mul_dvd_mul_right (Nat.mul_dvd_mul_left _ (double_cover hp hq hr ha)) _

end A211384OddTriple

#print axioms A211384OddTriple.cross_mul
#print axioms A211384OddTriple.double_cover
#print axioms A211384OddTriple.coupled
#print axioms A211384OddTriple.common_bound
