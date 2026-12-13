import A211384Cubic
import A211384CubicData
import A211384MillionPrefix

/-! # Cubic growth before the square, with the exact prefix supplied -/

namespace A211384SquareBound
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1

theorem cubic {p : ℕ} (hp : p.Prime) (hl : 500 < p) (hu : p ≤ 144900) :
    (a p)^3 < a (p^2-1) := by
  by_cases h : p ≤ 31250
  · exact A211384Cubic.predecessor hp hl h
  exact A211384CubicData.predecessor A211384Million.lookup_exact hp (by omega) hu

theorem growth {p : ℕ} (hp : p.Prime) (hl : 500 < p) (hu : p ≤ 144900) :
    (a p)^3 < a (p^2) :=
  (cubic hp hl hu).trans (A211384Prefix.increasing (Nat.sub_lt (pow_pos hp.pos 2) (by decide)))

end A211384SquareBound
