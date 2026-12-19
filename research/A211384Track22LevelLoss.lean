import A211384Track22LevelGcd

/-!
# Only the reduced quotient at the omitted cofactor changes the multiplier
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}

theorem level_old (hr : IsPrime r) (hx : 0<x) :
    multiplier (r*x) = Nat.gcd (a (r*x)/CoreMod r (r*x)) (Q r x) := by
  have hz := Nat.mul_pos (by have := hr.large;omega : 0<r) hx
  have ha : modulus (r*x)∣a (r*x) := by
    rw [←multiplier_eq hz]
    exact Nat.dvd_mul_left ..
  have hb := Nat.dvd_trans (core_dvd r (r*x)) ha
  have hc := divides (Nat.dvd_mul_left x r)
  have he (d) : d∣multiplier (r*x) ↔
      d∣Nat.gcd (a (r*x)/CoreMod r (r*x)) (Q r x) := by
    rw [multiplier,divisor_quot ha,core_lcm hr hx,←Nat.lcm_mul_left]
    constructor
    · intro h
      exact Nat.dvd_gcd ((divisor_quot hb).mpr (Nat.dvd_trans (Nat.dvd_lcm_left ..) h))
        ((divisor_quot hc).mpr (Nat.dvd_trans (Nat.dvd_lcm_right ..) h))
    intro h
    exact Nat.lcm_dvd ((divisor_quot hb).mp (Nat.dvd_trans h (Nat.gcd_dvd_left ..)))
      ((divisor_quot hc).mp (Nat.dvd_trans h (Nat.gcd_dvd_right ..)))
  exact Nat.dvd_antisymm ((he _).mp (Nat.dvd_refl _)) ((he _).mpr (Nat.dvd_refl _))

theorem level_cross (hh : u*x=v*y) (hu : 0<u) (hv : 0<v) :
    y∣residual u v*x := by
  obtain ⟨a,ha⟩ := (residual_spec hu (x:=residual u v) (v:=v)).mp (Nat.dvd_refl _)
  apply Nat.dvd_of_mul_dvd_mul_left hv
  rw [Nat.mul_left_comm,←Nat.mul_assoc,Nat.mul_comm v,ha,Nat.mul_right_comm,hh,Nat.mul_comm y v]
  exact Nat.dvd_mul_right_of_dvd (Nat.dvd_refl _) _

theorem level_div (hh : y∣u*x) :
    Nat.gcd k y ∣ u*Nat.gcd k x := by
  rw [←Nat.gcd_mul_left]
  exact Nat.dvd_gcd (Nat.dvd_mul_left_of_dvd (Nat.gcd_dvd_left ..) _)
    (Nat.dvd_trans (Nat.gcd_dvd_right ..) hh)

theorem LevelOn.denominators (h : LevelOn p r (r*x)) (hp : IsPrime p)
    (hr : IsPrime r) (hx : 1<x) :
    multiplier (p*(r*x)) ∣ residual (Q p (r*x)) (Q p x)*multiplier (r*x) ∧
    Nat.gcd (Q p (r*x)) (multiplier (r*x)) ∣
      residual (Q p x) (Q p (r*x))*multiplier (p*(r*x)) := by
  have hp' := hp.large
  have hr' := hr.large
  have ha := q_pos (by omega : 0<p) (by omega : 0<x)
  have hb := q_pos (by omega : 0<p) (Nat.mul_pos (by omega : 0<r) (by omega : 0<x))
  have he := ratio_swap (p:=p) (r:=r) (by omega : 0<x)
  rw [Nat.mul_comm (Q r (p*x))] at he
  rw [h.greedy hp hr hx,level_old hr (by omega)]
  exact ⟨Nat.dvd_trans (Nat.gcd_dvd_right ..) (level_div (level_cross he hb ha)),
    level_div (level_div (level_cross he.symm ha hb))⟩

end A211384Rounding
#print axioms A211384Rounding.level_old
#print axioms A211384Rounding.level_cross
#print axioms A211384Rounding.level_div
#print axioms A211384Rounding.LevelOn.denominators
