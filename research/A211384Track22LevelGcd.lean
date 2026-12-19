import A211384Track22LevelDivisor

/-!
# Exact contribution of the omitted prime to the multiplier
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}

theorem LevelOn.greedy (h : LevelOn p r (r*x)) (hp : IsPrime p)
    (hr : IsPrime r) (hx : 1<x) :
    multiplier (p*(r*x)) = Nat.gcd (Q p (r*x))
      (Nat.gcd (a (r*x)/CoreMod r (r*x)) (Q r (p*x))) := by
  have hp' := hp.large
  have hr' := hr.large
  have hx' := lt_index hr' (by omega : 0<x)
  have hz : 0<r*x := by omega
  have ht := Nat.mul_pos (by omega : 0<p) hz
  have ha := Nat.dvd_trans (core_dvd r (r*x)) (modulus_dvd (by omega))
  have hv := q_pos (by omega : 0<p) hz
  have he (d) : d∣multiplier (p*(r*x)) ↔
      d∣Nat.gcd (Q p (r*x)) (Nat.gcd (a (r*x)/CoreMod r (r*x)) (Q r (p*x))) := by
    rw [←Nat.mul_dvd_mul_iff_right (modulus_pos _),multiplier_eq ht,h.formula hp hr hx,
      ←Nat.lcm_mul_left,←Nat.lcm_mul_left]
    have h₁ : d*a (r*x)∣a (p*(r*x)) ↔ d∣Q p (r*x) :=
      (divisor_quot (divides (Nat.dvd_mul_left ..))).symm
    have h₂ : d*(Q p (r*x)*CoreMod r (r*x))∣a (p*(r*x)) ↔ d∣a (r*x)/CoreMod r (r*x) := by
      rw [divisor_quot ha]
      rw [Nat.mul_left_comm,←quot, Nat.mul_dvd_mul_iff_left hv]
    have h₃ : d*a (p*x)∣a (p*(r*x)) ↔ d∣Q r (p*x) := by
      rw [Nat.mul_left_comm p r]
      exact (divisor_quot (divides (Nat.dvd_mul_left ..))).symm
    constructor
    · intro hh
      have hc := Nat.dvd_trans (Nat.dvd_lcm_right ..) hh
      exact Nat.dvd_gcd (h₁.mp (Nat.dvd_trans (Nat.dvd_lcm_left ..) hh))
        (Nat.dvd_gcd (h₂.mp (Nat.dvd_trans (Nat.dvd_lcm_left ..) hc))
          (h₃.mp (Nat.dvd_trans (Nat.dvd_lcm_right ..) hc)))
    intro hh
    have hc := Nat.dvd_trans hh (Nat.gcd_dvd_right ..)
    exact Nat.lcm_dvd (h₁.mpr (Nat.dvd_trans hh (Nat.gcd_dvd_left ..)))
      (Nat.lcm_dvd (h₂.mpr (Nat.dvd_trans hc (Nat.gcd_dvd_left ..)))
        (h₃.mpr (Nat.dvd_trans hc (Nat.gcd_dvd_right ..))))
  exact Nat.dvd_antisymm ((he _).mp (Nat.dvd_refl _)) ((he _).mpr (Nat.dvd_refl _))

end A211384Rounding
#print axioms A211384Rounding.LevelOn.greedy
