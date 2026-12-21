import A211384Track22FiniteGreedyOriginIntervalsOthers

/-!
# An exact valuation estimate using the three families of overlapping intervals
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

variable {l : Finset Nat}

theorem origin_band_gap {Z C R : Nat} (hc : y≤C) (hd : x≤C ∨ x≤Z) :
    (x-max Z i + (y-j))-(C-R) ≤
      min x y - max Z (max i j) + (min x R-max Z i) + (min y R-j) := by
  omega

theorem origin_band_value (hp : IsPrime p) (hq : IsPrime q) (hz : 0<z)
    (hl : l⊆primeRows z) (hi : i∈l) (b t : Nat) :
    let R:=((l.erase i).lcm (originReduced p q z b)).factorization t
    let Z:=(originFull z b).factorization t
    let I:=originQuadRest p b i t l
    let J:=originQuadRest q b i t l
    let X:=originQuadHit p b i t
    let Y:=originQuadHit q b i t
    (originRectPrivate p q z b l i).factorization t ≤
      min X Y - max Z (max I J) + (min X R-max Z I) + (min Y R-J) := by
  have hp' := Nat.zero_lt_of_lt hp.large
  have hq' := Nat.zero_lt_of_lt hq.large
  have hu := origin_rect_pos hp' hq hz hl b
  have hv := origin_rect_pos hp' hq hz (Finset.Subset.trans (Finset.erase_subset i l) hl) b
  have h₁ : 0<originDelta (originBaseD p z b) l i :=
    Nat.pos_of_dvd_of_pos (residual_dvd ..) (Nat.pos_of_dvd_of_pos (Finset.dvd_lcm hi) hu.1)
  have h₂ := origin_quad_delta hq' hz hl hi b
  have h₃ : 0<originDelta (originReduced p q z b) l i :=
    Nat.pos_of_dvd_of_pos (residual_dvd ..) (Nat.pos_of_dvd_of_pos (Finset.dvd_lcm hi) hu.2)
  rw [originRectPrivate,joint_value_residual (Nat.mul_pos h₁ h₂) h₃,
    origin_value_mul h₁ h₂,origin_base_value hp' hz hl hi,
    origin_quad_value hq' hz hl hi,originDelta,
    joint_value_residual (Nat.pos_of_dvd_of_pos (Finset.dvd_lcm hi) hu.2) hv.2]
  have hh := origin_rect_compare hp hq hz ((prime_rows_iff hz).mp (hl hi)).1 b t
  exact origin_band_gap hh.1 hh.2

end A211384Rounding
#print axioms A211384Rounding.origin_band_gap
#print axioms A211384Rounding.origin_band_value
