import A211384Track22OrbitMeshLift

/-!
# Initial square ratios and the first doubling bounds
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

set_option maxRecDepth 30000 in
set_option maxHeartbeats 4000000 in
theorem orbit_mesh_samples :
    a 3*a 3 < a 9 ∧ a 5*a 5 < a 16 ∧ a 8*a 8 < a 32 ∧
    a 10*a 10 < a 64 ∧ a 19*a 19 < a 96 ∧
    3*a 10 ≤ a 20 ∧ 3*a 11 ≤ a 22 ∧ 3*a 12 ≤ a 24 ∧
    3*a 13 ≤ a 26 ∧ 3*a 14 ≤ a 28 ∧ 3*a 16 ≤ a 30 ∧ 3*a 18 ≤ a 32 := by
  decide +kernel

theorem orbit_mesh_small (hx : 3 ≤ x) (hu : x < 20) : a x*a x < a (x*x) := by
  obtain ⟨h₁,h₂,h₃,h₄,h₅,_⟩ := orbit_mesh_samples
  have f {i j k : Nat} (h : a i*a i < a j) (hi : x ≤ i) (hk : k ≤ x) (hj : j ≤ k*k) :
      a x*a x < a (x*x) :=
    Nat.lt_of_le_of_lt (Nat.mul_le_mul (term_mono hi) (term_mono hi))
      (Nat.lt_of_lt_of_le h (term_mono (Nat.le_trans hj (Nat.mul_le_mul hk hk))))
  by_cases h : x ≤ 3
  · exact f h₁ h hx (by decide)
  by_cases h : x ≤ 5
  · exact f h₂ h (by omega : 4 ≤ x) (by decide)
  by_cases h : x ≤ 8
  · exact f h₃ h (by omega : 6 ≤ x) (by decide)
  by_cases h : x ≤ 10
  · exact f h₄ h (by omega : 9 ≤ x) (by decide)
  exact f h₅ (by omega) (by omega : 11 ≤ x) (by decide)

end A211384Rounding
#print axioms A211384Rounding.orbit_mesh_samples
#print axioms A211384Rounding.orbit_mesh_small
