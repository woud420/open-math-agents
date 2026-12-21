import A211384Track22FiniteGreedyOriginOrbitBalance

/-!
# All four mixed faces are proper even if the first common charge meets at the full index
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

def originOrbitTotal (p r s x : Nat) :=
  originOrbitBill p r x*originOrbitBill p s x*(originOrbitBill p s (p*x)*originOrbitBill p r (p*x))

theorem Peak.origin_orbit_base_large (h : Peak p p z) (hz : 11≤z)
    (hs : (test p p z).oneSided (a (z-1)+2)) (hf : (test p p z).fits (a (z-1)+2))
    (hi : i∈originCaps p z) (hj : j∈originCaps p z) (hn : j≠i) :
    1<Nat.gcd i j := by
  have hp := h.pair.left.large
  have hz' := Nat.zero_lt_of_lt h.base
  have hr := ((origin_caps_iff hz').mp hi).1
  have ht := ((origin_caps_iff hz').mp hj).1.2
  have hx := Nat.gcd_pos_of_pos_left j hr.1.1
  by_contra! he
  have hw := (origin_orbit_delete hz' hi hj hn).2.2
  rw [show Nat.gcd i j=1 by omega,Nat.mul_one] at hw
  have hm : z < p*p*z := lt_index (by have := Nat.mul_le_mul hp hp;omega) hz'
  have hv : 5*a z≤9*a (z-1) := by
    conv_rhs => rw [hw]
    conv_lhs => rw [hw]
    exact h.before.step_semi hr.2 ht (by rwa [←hw])
  exact h.step_failure hz (by omega) hs hv hf

theorem origin_orbit_total (h : Prior (p*p*(r*s*x))) (hp : IsPrime p) (hr : IsPrime r)
    (hs : IsPrime s) (hpr : p≠r) (hps : p≠s) (hx : 1<x) :
    originOrbitFaces p r s x ≤ originOrbitTotal p r s x := by
  have hp' := Nat.zero_lt_of_lt hp.large
  have hr' := Nat.zero_lt_of_lt hr.large
  have hs' := Nat.zero_lt_of_lt hs.large
  have hx' := Nat.zero_lt_of_lt hx
  have hn : 1<p*x := lt_of_lt_of_le hp.large (Nat.le_mul_of_pos_right _ hx')
  have hl : p*r*(p*x)<p*p*(r*s*x) := by
    rw [show p*p*(r*s*x)=s*(p*r*(p*x)) by ac_rfl]
    exact lt_index hs.large (Nat.mul_pos (Nat.mul_pos hp' hr') (Nat.mul_pos hp' hx'))
  have hm : p*s*(p*x)<p*p*(r*s*x) := by
    rw [show p*p*(r*s*x)=r*(p*s*(p*x)) by ac_rfl]
    exact lt_index hr.large (Nat.mul_pos (Nat.mul_pos hp' hs') (Nat.mul_pos hp' hx'))
  have hv := lt_index hp.large hx'
  have h₁ := origin_orbit_bill_bounds h hp hr hpr hx
    (lt_trans (Nat.mul_lt_mul_of_pos_left hv (Nat.mul_pos hp' hr')) hl)
  have h₂ := origin_orbit_bill_bounds h hp hs hps hx
    (lt_trans (Nat.mul_lt_mul_of_pos_left hv (Nat.mul_pos hp' hs')) hm)
  have h₃ := origin_orbit_bill_bounds h hp hs hps hn hm
  have h₄ := origin_orbit_bill_bounds h hp hr hpr hn hl
  exact Nat.mul_le_mul (Nat.mul_le_mul h₁.2 (le_trans h₂.1 h₂.2))
    (Nat.mul_le_mul h₃.2 (le_trans h₄.1 h₄.2))

end A211384Rounding
#print axioms A211384Rounding.Peak.origin_orbit_base_large
#print axioms A211384Rounding.origin_orbit_total
