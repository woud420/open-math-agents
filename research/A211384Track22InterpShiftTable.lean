import A211384Track22InterpShiftData

/-!
# Lower bound twelve for the initial range from 29 through 338
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}

set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
theorem shift_tail : 12*a 338≤a 450 := by decide +kernel

theorem shift_table (hl : 29≤x) (hu : x<339) : 12≤Q 2 x := by
  obtain ⟨g1,g2,g3,g4,g5,g6,g7,g8,g9,g10,g11,g12,g13,g14,g15,_⟩ := shift_data
  have f {i j : Nat} (h : 12*a i≤a j) (hi : x≤i) (hj : j≤2*x) : 12≤Q 2 x := by
    apply Nat.le_of_mul_le_mul_right _ (positive (by omega : 0<x))
    rw [quot]
    exact Nat.le_trans (Nat.mul_le_mul_left _ (term_mono hi)) (Nat.le_trans h (term_mono hj))
  by_cases hh : x≤29
  · exact f g1 hh (by omega)
  by_cases hh : x≤30
  · exact f g2 hh (by omega)
  by_cases hh : x≤31
  · exact f g3 hh (by omega)
  by_cases hh : x≤33
  · exact f g4 hh (by omega)
  by_cases hh : x≤34
  · exact f g5 hh (by omega)
  by_cases hh : x≤37
  · exact f g6 hh (by omega)
  by_cases hh : x≤38
  · exact f g7 hh (by omega)
  by_cases hh : x≤47
  · exact f g8 hh (by omega)
  by_cases hh : x≤55
  · exact f g9 hh (by omega)
  by_cases hh : x≤63
  · exact f g10 hh (by omega)
  by_cases hh : x≤71
  · exact f g11 hh (by omega)
  by_cases hh : x≤99
  · exact f g12 hh (by omega)
  by_cases hh : x≤129
  · exact f g13 hh (by omega)
  by_cases hh : x≤161
  · exact f g14 hh (by omega)
  by_cases hh : x≤233
  · exact f g15 hh (by omega)
  exact f shift_tail (by omega) (by omega)

end A211384Rounding
#print axioms A211384Rounding.shift_tail
#print axioms A211384Rounding.shift_table
