import A211384Track22FiniteGreedyOriginOrbitBounds

/-!
# The four mixed faces draw on disjoint greedy multipliers
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

def originOrbitSide (p r x : Nat) := originOrbitInside (p*r*x) (p*x) (r*x)
def originOrbitDouble (p r x : Nat) := originOrbitSide p r x ∪ originOrbitSide p r (p*x)
def originOrbitFour (p r s x : Nat) := originOrbitDouble p r x ∪ originOrbitDouble p s x

theorem origin_orbit_side (hp : 0<p) (hr : 0<r) (hx : 0<x) :
    u∈originOrbitSide p r x ↔ u∣p*r*x ∧ ¬u∣p*x ∧ ¬u∣r*x := by
  rw [originOrbitSide,originOrbitInside,Finset.mem_sdiff,Finset.mem_sdiff,Nat.mem_divisors,
    Nat.mem_divisors,Nat.mem_divisors]
  have := (Nat.mul_pos (Nat.mul_pos hp hr) hx).ne'
  have := (Nat.mul_pos hp hx).ne'
  have := (Nat.mul_pos hr hx).ne'
  tauto

theorem origin_orbit_step_disjoint (hp : 0<p) (hr : 0<r) (hx : 0<x) :
    Disjoint (originOrbitSide p r x) (originOrbitSide p r (p*x)) := by
  apply Finset.disjoint_left.mpr
  intro u hu hv
  apply ((origin_orbit_side hp hr (Nat.mul_pos hp hx)).mp hv).2.2
  rw [←Nat.mul_assoc,Nat.mul_comm r p]
  exact ((origin_orbit_side hp hr hx).mp hu).1

theorem origin_orbit_double (hp : IsPrime p) (hr : IsPrime r) (hne : p≠r)
    (hx : 0<x) (hu : u∈originOrbitDouble p r x) :
    u∣r*(p*p*x) ∧ ¬u∣p*p*x := by
  have hp' := Nat.zero_lt_of_lt hp.large
  have hr' := Nat.zero_lt_of_lt hr.large
  rcases Finset.mem_union.mp hu with hu|hu
  · have hv := (origin_orbit_side hp' hr' hx).mp hu
    refine ⟨Nat.dvd_trans hv.1 (by
      rw [show r*(p*p*x)=p*(p*r*x) by ac_rfl];exact Nat.dvd_mul_left ..),?_⟩
    intro hh
    have hd := Nat.dvd_gcd hv.1 hh
    rw [Nat.gcd_mul_right,Nat.gcd_mul_left,((Nat.coprime_primes
      (prime_iff.mp hr) (prime_iff.mp hp)).mpr hne.symm).gcd_eq_one,Nat.mul_one] at hd
    exact hv.2.1 hd
  have hv := (origin_orbit_side hp' hr' (Nat.mul_pos hp' hx)).mp hu
  rw [show r*(p*p*x)=p*r*(p*x) by ac_rfl,Nat.mul_assoc p p]
  exact ⟨hv.1,hv.2.1⟩

theorem origin_orbit_distinct (hp : IsPrime p) (hr : IsPrime r) (hs : IsPrime s)
    (hpr : p≠r) (hps : p≠s) (hrs : r≠s) (hx : 0<x) :
    Disjoint (originOrbitDouble p r x) (originOrbitDouble p s x) := by
  apply Finset.disjoint_left.mpr
  intro u hu hv
  have ha := origin_orbit_double hp hr hpr hx hu
  have hb := origin_orbit_double hp hs hps hx hv
  have hd := Nat.dvd_gcd ha.1 hb.1
  rw [Nat.gcd_mul_right,((Nat.coprime_primes (prime_iff.mp hr)
    (prime_iff.mp hs)).mpr hrs).gcd_eq_one,Nat.one_mul] at hd
  exact ha.2 hd

theorem origin_orbit_four (hp : IsPrime p) (hr : IsPrime r) (hs : IsPrime s)
    (hpr : p≠r) (hps : p≠s) (hrs : r≠s) (hx : 0<x) :
    originOrbitTotal p r s x=∏ u∈originOrbitFour p r s x,multiplier u := by
  have hp' := Nat.zero_lt_of_lt hp.large
  have hr' := Nat.zero_lt_of_lt hr.large
  have hs' := Nat.zero_lt_of_lt hs.large
  rw [originOrbitFour,Finset.prod_union (origin_orbit_distinct hp hr hs hpr hps hrs hx),
    originOrbitDouble,originOrbitDouble,Finset.prod_union (origin_orbit_step_disjoint hp' hr' hx),
    Finset.prod_union (origin_orbit_step_disjoint hp' hs' hx)]
  unfold originOrbitTotal originOrbitBill originOrbitSide
  ac_rfl

end A211384Rounding
#print axioms A211384Rounding.origin_orbit_side
#print axioms A211384Rounding.origin_orbit_step_disjoint
#print axioms A211384Rounding.origin_orbit_double
#print axioms A211384Rounding.origin_orbit_distinct
#print axioms A211384Rounding.origin_orbit_four
