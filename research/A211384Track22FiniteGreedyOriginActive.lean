import A211384Track22FiniteGreedyOriginPool

/-!
# Split the exceptional factors into deep suppliers and individual shallow increments
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

def originLevelCost (p z d i : Nat) := originPiece p (a z*d) i

def originActive (p z d b : Nat) :=
  z.properDivisors.filter (fun i=>¬originLevelCost p z d i∣b)

def originDeep (p z d b k : Nat) :=
  (originActive p z d b).filter (fun i=>k*i≤z)

def originClose (p z d b k : Nat) :=
  z.properDivisors.filter (fun i=>i∈originActive p z d b ∧ z<k*i)

theorem origin_active_row (hz : 0<z) (hi : i∈originActive p z d b) :
    CornerIndex z i := (corner_row_iff hz).mp (Finset.mem_filter.mp hi).1

theorem origin_deep_row (hz : 0<z) (hi : i∈originDeep p z d b k) :
    CornerIndex z i := origin_active_row hz (Finset.mem_filter.mp hi).1

theorem origin_close_row (hz : 0<z) (hi : i∈originClose p z d b k) :
    CornerIndex z i := (corner_row_iff hz).mp (Finset.mem_filter.mp hi).1

theorem origin_active_no_cover (hp : 0<p) (hz : 0<z) (hi : i∈originActive p z d b) :
    ¬a (p*i)∣a z*d :=
  fun hd=>(Finset.mem_filter.mp hi).2
    (origin_piece_zero hp (origin_active_row hz hi).1 hd _)

def originExtra (p z d b i : Nat) := residual (originLevelCost p z d i) b

theorem origin_level_pos (hp : 0<p) (hi : 0< i) (z d : Nat) :
    0<originLevelCost p z d i := origin_piece_pos hp hi _

theorem origin_extra_pos (hp : 0<p) (hi : 0< i) (z d b : Nat) :
    0<originExtra p z d b i :=
  Nat.pos_of_dvd_of_pos (residual_dvd ..) (origin_level_pos hp hi _ _)

def originCloseCost (p z d b k : Nat) :=
  ∏ i∈originClose p z d b k, originExtra p z d b i

def originDeepCost (p z d b k : Nat) :=
  originPool p z d (originDeep p z d b k)

theorem origin_close_pos (hp : 0<p) (hz : 0<z) (d b k : Nat) :
    0<originCloseCost p z d b k :=
  Finset.prod_pos (fun _ hi=>origin_extra_pos hp (origin_close_row hz hi).1 _ _ _)

theorem origin_deep_pos (hp : 0<p) (hz : 0<z) (d b k : Nat) :
    0<originDeepCost p z d b k :=
  origin_pool_pos hp (fun _ hj=>origin_deep_row hz hj) d

end A211384Rounding
#print axioms A211384Rounding.origin_active_no_cover
#print axioms A211384Rounding.origin_close_pos
#print axioms A211384Rounding.origin_deep_pos
