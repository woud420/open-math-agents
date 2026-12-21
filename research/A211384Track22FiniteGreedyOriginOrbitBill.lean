import A211384Track22FiniteGreedyOriginOrbitValue

/-!
# Each prime component charges the chosen target's earlier increase or incomparable pairs
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

variable {D f : Nat→Nat}

theorem origin_orbit_pos (hp : 0<p) (hz : 0<z) (b i : Nat) :
    0<originOrbit b p z i :=
  Nat.pos_of_dvd_of_pos (residual_dvd ..) (origin_outside_loss_pos hp hz i)

theorem OriginOrbitMap.dvd (hf : OriginOrbitMap p z f) (hb : 0<b) (hp : 0<p) (hz : 0<z)
    (hi : i∈originCaps p z) (hj : j∈originCaps p z) :
    originOrbitPart f j (originOrbit b p z i) ∣ originOrbitQuot p i j^2 ∧
    originOrbitPart f j (originOrbit b p z i) ∣
      residual (lossDiv p p j*originOrbitMeet p i j^2) (originOrbitSpan b z^4) := by
  have hj' := ((origin_caps_iff hz).mp hj).1.1.1
  have hh := origin_outside_loss_pos hp hz i
  have hq := Nat.pow_pos (origin_orbit_quot_pos hp hj' i) (n:=2)
  have hm := Nat.mul_pos (loss_pos (q:=p) hp hj')
    (Nat.pow_pos (origin_orbit_meet_pos hp hj' i) (n:=2))
  constructor
  · apply origin_orbit_part_dvd
    intro t ht he
    have hv := (hf.value hp hz hi t).1
    rw [he] at hv
    exact ((Nat.mem_primeFactors.mp ht).1.pow_dvd_iff_le_factorization hq.ne').mpr
      (le_trans (joint_value_dvd (origin_orbit_pos hp hz b i) hh (residual_dvd ..) t) hv)
  apply origin_orbit_part_dvd
  intro t ht he
  have hv := (hf.value hp hz hi t).2
  rw [he] at hv
  have hv' : 0<originOrbitSpan b z^4 := Nat.pow_pos (Nat.pow_pos hb)
  have hy := Nat.pos_of_dvd_of_pos (residual_dvd _ (originOrbitSpan b z^4)) hm
  apply ((Nat.mem_primeFactors.mp ht).1.pow_dvd_iff_le_factorization hy.ne').mpr
  rw [originOrbit,joint_value_residual hh hv',joint_value_residual hm hv']
  exact Nat.sub_le_sub_right hv _

theorem OriginStrip.orbit_bill (h : OriginStrip D b) (hb : 0<b) (hp : IsPrime p) (hz : 0<z)
    (hf : OriginOrbitMap p z f) (hi : i∈originCaps p z) (hj : j∈originCaps p z) :
    originOrbitPart f j (originOrbit b p z i) ∣ lossDiv p p j*originOrbitCost D p i j^2 := by
  have hp' := Nat.zero_lt_of_lt hp.large
  have hi' := ((origin_caps_iff hz).mp hi).1.1
  have hj' := ((origin_caps_iff hz).mp hj).1.1
  apply Nat.dvd_trans (hf.dvd hb hp' hz hi hj).2
  rw [residual_spec (Nat.mul_pos (loss_pos hp' hj'.1) (Nat.pow_pos (origin_orbit_meet_pos hp' hj'.1 i))),
    show (4:Nat)=2*2 from rfl,Nat.pow_mul,Nat.mul_assoc,←Nat.mul_pow]
  exact Nat.mul_dvd_mul_left _ (pow_dvd_pow_of_dvd (h.orbit_meet hp hi' hj') _)

end A211384Rounding
#print axioms A211384Rounding.origin_orbit_pos
#print axioms A211384Rounding.OriginOrbitMap.dvd
#print axioms A211384Rounding.OriginStrip.orbit_bill
