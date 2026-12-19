import A211384Track22Select

/-!
# Loss divisors under a change of prime pair
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}


def residual (u v : Nat) := u / Nat.gcd u v

theorem residual_mul (u v : Nat) : residual u v*Nat.gcd u v=u :=
  Nat.div_mul_cancel (Nat.gcd_dvd_left ..)

theorem residual_dvd (u v : Nat) : residual u v ∣ u :=
  Nat.div_dvd_of_dvd (Nat.gcd_dvd_left ..)

theorem residual_spec (hu : 0<u) : residual u v ∣ x ↔ u∣x*v := by
  have hg := Nat.gcd_pos_of_pos_left v hu
  constructor
  · intro hh
    have he := Nat.mul_dvd_mul hh (Nat.gcd_dvd_right u v)
    rw [residual_mul] at he
    exact he
  intro hh
  apply (Nat.coprime_div_gcd_div_gcd hg).dvd_of_dvd_mul_right
  apply Nat.dvd_of_mul_dvd_mul_right hg
  rw [Nat.div_mul_cancel (Nat.gcd_dvd_left u v),Nat.mul_assoc,
    Nat.div_mul_cancel (Nat.gcd_dvd_right u v)]
  exact hh

theorem residual_large (hv : 0<v) (hl : v<u) : 1<residual u v := by
  have hg := Nat.gcd_le_right u hv
  apply Nat.lt_of_mul_lt_mul_right (a:=Nat.gcd u v)
  rw [Nat.one_mul,residual_mul]
  omega

theorem ratio_swap (hx : 0<x) : Q p (r*x)*Q r x=Q r (p*x)*Q p x := by
  apply Nat.eq_of_mul_eq_mul_right (positive hx)
  rw [Nat.mul_assoc,Nat.mul_assoc (Q r (p*x)),quot,quot,quot,quot,Nat.mul_left_comm]

theorem cross_divides (hx : 0<x) (hq : 0<q) :
    Q p (q*x)∣Q p (q*(r*x))*Q r (q*x) := by
  apply Nat.dvd_of_mul_dvd_mul_right (positive (Nat.mul_pos hq hx))
  rw [Nat.mul_assoc,quot,quot,Nat.mul_left_comm r q,quot,
    Nat.mul_left_comm q r,Nat.mul_left_comm p r]
  exact divides (Nat.dvd_mul_left ..)

theorem coprime_sub (hd : d∣u) (h : Nat.Coprime u v) : Nat.Coprime d v := by
  apply Nat.eq_one_of_dvd_one
  rw [←h.gcd_eq_one]
  exact Nat.dvd_gcd (Nat.dvd_trans (Nat.gcd_dvd_left ..) hd) (Nat.gcd_dvd_right ..)

end A211384Rounding
#print axioms A211384Rounding.residual_spec
#print axioms A211384Rounding.residual_large
#print axioms A211384Rounding.ratio_swap
#print axioms A211384Rounding.cross_divides
#print axioms A211384Rounding.coprime_sub
