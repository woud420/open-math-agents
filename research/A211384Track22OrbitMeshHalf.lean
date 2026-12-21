import A211384Track22OrbitMeshSmall

/-!
# Bounding the largest possible proper divisor term at a prime power
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem Prior.orbit_mesh_half (h : Prior n) (hx : 10 ≤ x) (hn : 2*x < n) :
    3*a x ≤ a (2*x) := by
  by_cases hl : 19 ≤ x
  · have ht := Nat.mul_le_mul_right (a x) (h.step_five hl hn)
    rw [quot] at ht
    omega
  obtain ⟨_,_,_,_,_,h₁,h₂,h₃,h₄,h₅,h₆,h₇⟩ := orbit_mesh_samples
  have f {i j : Nat} (hs : 3*a i ≤ a j) (hi : x ≤ i) (hj : j ≤ 2*x) :
      3*a x ≤ a (2*x) :=
    Nat.le_trans (Nat.mul_le_mul_left _ (term_mono hi)) (Nat.le_trans hs (term_mono hj))
  by_cases h : x ≤ 10
  · exact f h₁ h (by omega)
  by_cases h : x ≤ 11
  · exact f h₂ h (by omega)
  by_cases h : x ≤ 12
  · exact f h₃ h (by omega)
  by_cases h : x ≤ 13
  · exact f h₄ h (by omega)
  by_cases h : x ≤ 14
  · exact f h₅ h (by omega)
  by_cases h : x ≤ 16
  · exact f h₆ h (by omega)
  exact f h₇ (by omega) (by omega)

theorem Prior.orbit_mesh_greedy (h : Prior n) (hx : 20 ≤ x) (hn : x < n)
    (hm : modulus x ≤ a (x/2)) : 2*a x ≤ 3*a (x-1) := by
  have hh := h.orbit_mesh_half (by omega : 10 ≤ x/2) (by omega)
  have := term_mono (by omega : 2*(x/2) ≤ x)
  have := step_le (by omega : 3 ≤ x)
  omega

end A211384Rounding
#print axioms A211384Rounding.Prior.orbit_mesh_half
#print axioms A211384Rounding.Prior.orbit_mesh_greedy
