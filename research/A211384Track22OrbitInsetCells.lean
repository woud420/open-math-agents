import A211384Track22OrbitInsetWide

/-!
# Finite intervals for products of the two predecessors
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem orbit_inset_cell {l r : Nat} (hi : x ≤ i) (hj : y ≤ j) (hv : v ≤ x)
    (hl : l ≤ y) (hr : r ≤ (v-1)*(l-1)) (hh : 2*(a i*a j) < a r) :
    2*(a x*a y) < a ((x-1)*(y-1)) :=
  Nat.lt_of_le_of_lt (Nat.mul_le_mul_left _ (Nat.mul_le_mul (term_mono hi) (term_mono hj)))
    (Nat.lt_of_lt_of_le hh (term_mono (Nat.le_trans hr
      (Nat.mul_le_mul (Nat.sub_le_sub_right hv 1) (Nat.sub_le_sub_right hl 1)))))

set_option maxRecDepth 36000 in
set_option maxHeartbeats 10000000 in
theorem orbit_inset_cells_4 (hx : 11 ≤ x) (hu : x ≤ 95) (hy : 4 ≤ y) (hv : y ≤ 4) :
    2*(a x*a y) < a ((x-1)*(y-1)) := by
  have hs : 2*(a 13*a 4) < a 28 ∧
      2*(a 15*a 4) < a 38 ∧
      2*(a 17*a 4) < a 40 ∧
      2*(a 19*a 4) < a 51 ∧
      2*(a 27*a 4) < a 57 ∧
      2*(a 51*a 4) < a 80 ∧
      2*(a 95*a 4) < a 140 := by decide +kernel
  obtain ⟨h0,h1,h2,h3,h4,h5,h6⟩ := hs
  by_cases h : x ≤ 13
  · exact orbit_inset_cell h hv (by omega : 11 ≤ x) hy (by decide) h0
  by_cases h : x ≤ 15
  · exact orbit_inset_cell h hv (by omega : 14 ≤ x) hy (by decide) h1
  by_cases h : x ≤ 17
  · exact orbit_inset_cell h hv (by omega : 16 ≤ x) hy (by decide) h2
  by_cases h : x ≤ 19
  · exact orbit_inset_cell h hv (by omega : 18 ≤ x) hy (by decide) h3
  by_cases h : x ≤ 27
  · exact orbit_inset_cell h hv (by omega : 20 ≤ x) hy (by decide) h4
  by_cases h : x ≤ 51
  · exact orbit_inset_cell h hv (by omega : 28 ≤ x) hy (by decide) h5
  exact orbit_inset_cell hu hv (by omega : 52 ≤ x) hy (by decide) h6

set_option maxRecDepth 36000 in
set_option maxHeartbeats 10000000 in
theorem orbit_inset_cells_5 (hx : 7 ≤ x) (hu : x ≤ 95) (hy : 5 ≤ y) (hv : y ≤ 5) :
    2*(a x*a y) < a ((x-1)*(y-1)) := by
  have hs : 2*(a 7*a 5) < a 22 ∧
      2*(a 11*a 5) < a 28 ∧
      2*(a 15*a 5) < a 39 ∧
      2*(a 27*a 5) < a 58 ∧
      2*(a 57*a 5) < a 105 ∧
      2*(a 95*a 5) < a 144 := by decide +kernel
  obtain ⟨h0,h1,h2,h3,h4,h5⟩ := hs
  by_cases h : x ≤ 7
  · exact orbit_inset_cell h hv (by omega : 7 ≤ x) hy (by decide) h0
  by_cases h : x ≤ 11
  · exact orbit_inset_cell h hv (by omega : 8 ≤ x) hy (by decide) h1
  by_cases h : x ≤ 15
  · exact orbit_inset_cell h hv (by omega : 12 ≤ x) hy (by decide) h2
  by_cases h : x ≤ 27
  · exact orbit_inset_cell h hv (by omega : 16 ≤ x) hy (by decide) h3
  by_cases h : x ≤ 57
  · exact orbit_inset_cell h hv (by omega : 28 ≤ x) hy (by decide) h4
  exact orbit_inset_cell hu hv (by omega : 58 ≤ x) hy (by decide) h5

set_option maxRecDepth 36000 in
set_option maxHeartbeats 10000000 in
theorem orbit_inset_cells_6 (hx : 7 ≤ x) (hu : x ≤ 95) (hy : 6 ≤ y) (hv : y ≤ 6) :
    2*(a x*a y) < a ((x-1)*(y-1)) := by
  have hs : 2*(a 7*a 6) < a 29 ∧
      2*(a 8*a 6) < a 34 ∧
      2*(a 13*a 6) < a 38 ∧
      2*(a 23*a 6) < a 64 ∧
      2*(a 55*a 6) < a 106 ∧
      2*(a 95*a 6) < a 165 := by decide +kernel
  obtain ⟨h0,h1,h2,h3,h4,h5⟩ := hs
  by_cases h : x ≤ 7
  · exact orbit_inset_cell h hv (by omega : 7 ≤ x) hy (by decide) h0
  by_cases h : x ≤ 8
  · exact orbit_inset_cell h hv (by omega : 8 ≤ x) hy (by decide) h1
  by_cases h : x ≤ 13
  · exact orbit_inset_cell h hv (by omega : 9 ≤ x) hy (by decide) h2
  by_cases h : x ≤ 23
  · exact orbit_inset_cell h hv (by omega : 14 ≤ x) hy (by decide) h3
  by_cases h : x ≤ 55
  · exact orbit_inset_cell h hv (by omega : 24 ≤ x) hy (by decide) h4
  exact orbit_inset_cell hu hv (by omega : 56 ≤ x) hy (by decide) h5

set_option maxRecDepth 36000 in
set_option maxHeartbeats 10000000 in
theorem orbit_inset_cells_7 (hx : 7 ≤ x) (hu : x ≤ 95) (hy : 7 ≤ y) (hv : y ≤ 7) :
    2*(a x*a y) < a ((x-1)*(y-1)) := by
  have hs : 2*(a 8*a 7) < a 36 ∧
      2*(a 14*a 7) < a 45 ∧
      2*(a 37*a 7) < a 78 ∧
      2*(a 95*a 7) < a 166 := by decide +kernel
  obtain ⟨h0,h1,h2,h3⟩ := hs
  by_cases h : x ≤ 8
  · exact orbit_inset_cell h hv (by omega : 7 ≤ x) hy (by decide) h0
  by_cases h : x ≤ 14
  · exact orbit_inset_cell h hv (by omega : 9 ≤ x) hy (by decide) h1
  by_cases h : x ≤ 37
  · exact orbit_inset_cell h hv (by omega : 15 ≤ x) hy (by decide) h2
  exact orbit_inset_cell hu hv (by omega : 38 ≤ x) hy (by decide) h3

set_option maxRecDepth 36000 in
set_option maxHeartbeats 10000000 in
theorem orbit_inset_cells_8 (hx : 8 ≤ x) (hu : x ≤ 95) (hy : 8 ≤ y) (hv : y ≤ 8) :
    2*(a x*a y) < a ((x-1)*(y-1)) := by
  have hs : 2*(a 13*a 8) < a 42 ∧
      2*(a 37*a 8) < a 80 ∧
      2*(a 95*a 8) < a 191 := by decide +kernel
  obtain ⟨h0,h1,h2⟩ := hs
  by_cases h : x ≤ 13
  · exact orbit_inset_cell h hv (by omega : 8 ≤ x) hy (by decide) h0
  by_cases h : x ≤ 37
  · exact orbit_inset_cell h hv (by omega : 14 ≤ x) hy (by decide) h1
  exact orbit_inset_cell hu hv (by omega : 38 ≤ x) hy (by decide) h2

set_option maxRecDepth 36000 in
set_option maxHeartbeats 10000000 in
theorem orbit_inset_cells_9 (hx : 9 ≤ x) (hu : x ≤ 95) (hy : 9 ≤ y) (hv : y ≤ 13) :
    2*(a x*a y) < a ((x-1)*(y-1)) := by
  have hs : 2*(a 17*a 13) < a 58 ∧
      2*(a 57*a 13) < a 132 ∧
      2*(a 95*a 13) < a 198 := by decide +kernel
  obtain ⟨h0,h1,h2⟩ := hs
  by_cases h : x ≤ 17
  · exact orbit_inset_cell h hv (by omega : 9 ≤ x) hy (by decide) h0
  by_cases h : x ≤ 57
  · exact orbit_inset_cell h hv (by omega : 18 ≤ x) hy (by decide) h1
  exact orbit_inset_cell hu hv (by omega : 58 ≤ x) hy (by decide) h2

set_option maxRecDepth 36000 in
set_option maxHeartbeats 10000000 in
theorem orbit_inset_cells_14 (hx : 14 ≤ x) (hu : x ≤ 95) (hy : 14 ≤ y) (hv : y ≤ 18) :
    2*(a x*a y) < a ((x-1)*(y-1)) := by
  have hs : 2*(a 56*a 18) < a 169 ∧
      2*(a 95*a 18) < a 260 := by decide +kernel
  obtain ⟨h0,h1⟩ := hs
  by_cases h : x ≤ 56
  · exact orbit_inset_cell h hv (by omega : 14 ≤ x) hy (by decide) h0
  exact orbit_inset_cell hu hv (by omega : 57 ≤ x) hy (by decide) h1

set_option maxRecDepth 36000 in
set_option maxHeartbeats 10000000 in
theorem orbit_inset_cells_19 (hx : 19 ≤ x) (hu : x ≤ 95) (hy : 19 ≤ y) (hv : y ≤ 21) :
    2*(a x*a y) < a ((x-1)*(y-1)) := by
  have hs : 2*(a 95*a 21) < a 273 := by decide +kernel
  exact orbit_inset_cell hu hv (by omega : 19 ≤ x) hy (by decide) hs

end A211384Rounding
#print axioms A211384Rounding.orbit_inset_cells_4
#print axioms A211384Rounding.orbit_inset_cells_5
#print axioms A211384Rounding.orbit_inset_cells_6
#print axioms A211384Rounding.orbit_inset_cells_7
#print axioms A211384Rounding.orbit_inset_cells_8
#print axioms A211384Rounding.orbit_inset_cells_9
#print axioms A211384Rounding.orbit_inset_cells_14
#print axioms A211384Rounding.orbit_inset_cells_19
