import A211384Track22OrbitInsetCells

/-!
# An explicit margin already at the product of the predecessors
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem Prior.orbit_inset_long (h : Prior n) (hx : 96 ≤ x)
    (hy : 4 ≤ y) (hu : y ≤ 21) (hn : (x-1)*(y-1) < n) :
    2*(a x*a y) < a ((x-1)*(y-1)) := by
  have hl := Nat.mul_le_mul_left (x-1) (by omega : 3 ≤ y-1)
  have hg := Nat.mul_le_mul_right (a x) (h.pack_thirtySeven hx (by omega))
  rw [quot] at hg
  have hp := positive (by omega : 0 < x)
  by_cases hs : y ≤ 8
  · have hh := Nat.mul_le_mul_left (a x) (term_mono hs)
    rw [show a 8 = 18 by decide, Nat.mul_comm _ 18] at hh
    have := term_mono (by omega : 2*x ≤ (x-1)*(y-1))
    omega
  have ht := Nat.mul_le_mul_left (x-1) (by omega : 8 ≤ y-1)
  have hh := Nat.mul_le_mul_left (a x) (term_mono hu)
  rw [show a 21 = 156 by decide +kernel,Nat.mul_comm _ 156] at hh
  have hf := Nat.mul_le_mul_right (a (2*x)) (h.pack_thirtySeven (by omega : 96 ≤ 2*x) (by omega))
  rw [quot] at hf
  have := term_mono (by omega : 2*(2*x) ≤ (x-1)*(y-1))
  omega

theorem Prior.orbit_inset_both (h : Prior n) (hy : 4 ≤ y) (hl : y ≤ x)
    (hx : 7 ≤ x) (ht : y = 4 → 11 ≤ x) (hn : (x-1)*(y-1) < n) :
    2*(a x*a y) < a ((x-1)*(y-1)) := by
  by_cases hv : 22 ≤ y
  · exact h.orbit_inset_wide (by omega) hv hn
  by_cases hu : 96 ≤ x
  · exact h.orbit_inset_long hu hy (by omega) hn
  by_cases h : y ≤ 4
  · exact orbit_inset_cells_4 (by omega) (by omega) (by omega) h
  by_cases h : y ≤ 5
  · exact orbit_inset_cells_5 (by omega) (by omega) (by omega) h
  by_cases h : y ≤ 6
  · exact orbit_inset_cells_6 (by omega) (by omega) (by omega) h
  by_cases h : y ≤ 7
  · exact orbit_inset_cells_7 (by omega) (by omega) (by omega) h
  by_cases h : y ≤ 8
  · exact orbit_inset_cells_8 (by omega) (by omega) (by omega) h
  by_cases h : y ≤ 13
  · exact orbit_inset_cells_9 (by omega) (by omega) (by omega) h
  by_cases h : y ≤ 18
  · exact orbit_inset_cells_14 (by omega) (by omega) (by omega) h
  exact orbit_inset_cells_19 (by omega) (by omega) (by omega) (by omega)

end A211384Rounding
#print axioms A211384Rounding.Prior.orbit_inset_long
#print axioms A211384Rounding.Prior.orbit_inset_both
