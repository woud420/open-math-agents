import A211384TripleCoprime
import A211384TripleLocal

/-!
# Cancellation after reducing each pair separately
-/
namespace A211384Short
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy
open A211384Global A211384Edge A211384Prong A211384GreedyTable.Fifth
set_option maxHeartbeats 5000000
set_option maxRecDepth 48000

namespace Triple
open A211384GrowthTriple

variable {p q r n x y z L : ℕ}

/-- The pairs x,y,z contain the indicated singleton terms. -/
theorem cancel_three {u v w : ℕ} (hy : 0<y) (hz : 0<z)
    (hxy : u.lcm v ∣ x) (hxz : u.lcm w ∣ y) (hyz : v.lcm w ∣ z) :
    ((y.lcm z).lcm x)*(u*v*w) ∣ x*y*z*((u.gcd v).gcd w) := by
  let g := u.gcd v
  let B := y.lcm z
  have h₁ : u.lcm v ∣ x.gcd B :=
    Nat.dvd_gcd hxy (Nat.lcm_dvd (((Nat.dvd_lcm_left ..).trans hxz).trans
      (Nat.dvd_lcm_left ..)) (((Nat.dvd_lcm_left ..).trans hyz).trans (Nat.dvd_lcm_right ..)))
  have h₂ : g.lcm w ∣ y.gcd z := Nat.lcm_dvd
    (Nat.dvd_gcd ((Nat.gcd_dvd_left ..).trans ((Nat.dvd_lcm_left ..).trans hxz))
      ((Nat.gcd_dvd_right ..).trans ((Nat.dvd_lcm_left ..).trans hyz)))
    (Nat.dvd_gcd ((Nat.dvd_lcm_right ..).trans hxz) ((Nat.dvd_lcm_right ..).trans hyz))
  have h₃ := Nat.mul_dvd_mul_right h₁ (x.lcm B)
  have h₄ := Nat.mul_dvd_mul_right h₂ B
  rw [Nat.gcd_mul_lcm] at h₃
  unfold B at h₄
  rw [Nat.gcd_mul_lcm] at h₄
  have hd := Nat.mul_dvd_mul_right (Nat.mul_dvd_mul h₃ h₄) (g.gcd w)
  apply Nat.dvd_of_mul_dvd_mul_right (Nat.lcm_pos hy hz)
  calc
    _ = (u.lcm v)*(x.lcm B)*((g.lcm w)*B)*(g.gcd w) := by
      rw [show ((y.lcm z).lcm x)*(u*v*w)*B = (x.lcm B)*(u.lcm v)*B*(g*w) by
        change (B.lcm x)*_ * B = _
        rw [Nat.lcm_comm B x]
        unfold g
        rw [←Nat.gcd_mul_lcm u v]
        ring,← Nat.gcd_mul_lcm g w]
      ring
    _ ∣ x*B*(y*z)*(g.gcd w) := hd
    _ = _ := by unfold g B;ring
end Triple

end A211384Short
#print axioms A211384Short.Triple.cancel_three
