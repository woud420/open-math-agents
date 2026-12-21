import A211384Track22FiniteGreedyOriginWideLoadCost

/-!
# A truncated charge across all rows containing one forbidden endpoint
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

variable {K L T : Finset Nat}

def originLoadPiece (z u : Nat) :=
  if 0<u ∧ u<z then residual (a u) (a z) else a (z-1)^6

def originLoad (z : Nat) (T : Finset Nat) (r : Nat) :=
  ∏ u∈T,if u∣r then originLoadPiece z u else 1

theorem origin_load_piece_pos (hz : 1<z) (u : Nat) :
    0<originLoadPiece z u := by
  unfold originLoadPiece
  split
  · rename_i hh
    exact Nat.pos_of_dvd_of_pos (residual_dvd _ _) (positive hh.1)
  exact Nat.pow_pos (positive (by omega))

theorem origin_load_pos (hz : 1<z) (T : Finset Nat) (r : Nat) :
    0<originLoad z T r := by
  apply Finset.prod_pos
  intro u _
  split
  · exact origin_load_piece_pos hz _
  decide

end A211384Rounding
#print axioms A211384Rounding.origin_load_piece_pos
#print axioms A211384Rounding.origin_load_pos
