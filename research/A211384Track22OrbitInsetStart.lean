import A211384Track22OrbitMeshSquare
import A211384Track22StepSemi

/-!
# Initial estimates for the product just below a square
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
theorem orbit_inset_samples :
    2*(a 5*a 5) < a 20 ∧ 2*(a 6*a 6) < a 30 ∧ 2*(a 8*a 8) < a 42 ∧
    2*(a 14*a 14) < a 72 ∧ 2*(a 38*a 38) < a 192 ∧
    12*a 38 ≤ a 76 ∧ 12*a 47 ≤ a 78 ∧ 12*a 55 ≤ a 96 ∧
    12*a 63 ≤ a 112 ∧ 12*a 71 ≤ a 128 ∧ 12*a 96 ≤ a 144 := by
  decide +kernel

theorem orbit_inset_small (hx : 5 ≤ x) (hu : x ≤ 38) :
    2*(a x*a x) < a (x*(x-1)) := by
  obtain ⟨h₁,h₂,h₃,h₄,h₅,_⟩ := orbit_inset_samples
  have f {i j k : Nat} (h : 2*(a i*a i) < a j) (hi : x ≤ i) (hk : k ≤ x)
      (hj : j ≤ k*(k-1)) : 2*(a x*a x) < a (x*(x-1)) :=
    Nat.lt_of_le_of_lt (Nat.mul_le_mul_left _ (Nat.mul_le_mul (term_mono hi) (term_mono hi)))
      (Nat.lt_of_lt_of_le h (term_mono (Nat.le_trans hj (Nat.mul_le_mul hk (by omega)))))
  by_cases h : x ≤ 5
  · exact f h₁ h hx (by decide)
  by_cases h : x ≤ 6
  · exact f h₂ h (by omega : 6 ≤ x) (by decide)
  by_cases h : x ≤ 8
  · exact f h₃ h (by omega : 7 ≤ x) (by decide)
  by_cases h : x ≤ 14
  · exact f h₄ h (by omega : 9 ≤ x) (by decide)
  exact f h₅ hu (by omega : 15 ≤ x) (by decide)

theorem Prior.orbit_inset_twelve (h : Prior n) (hx : 38 ≤ x) (hn : 2*x < n) :
    12 ≤ Q 2 x := by
  by_cases hl : 96 ≤ x
  · have := h.pack_thirtySeven hl hn
    omega
  obtain ⟨_,_,_,_,_,h₁,h₂,h₃,h₄,h₅,h₆⟩ := orbit_inset_samples
  have f {i j : Nat} (hs : 12*a i ≤ a j) (hi : x ≤ i) (hj : j ≤ 2*x) : 12 ≤ Q 2 x := by
    apply Nat.le_of_mul_le_mul_right _ (positive (by omega : 0 < x))
    rw [quot]
    exact Nat.le_trans (Nat.mul_le_mul_left _ (term_mono hi)) (Nat.le_trans hs (term_mono hj))
  by_cases h : x ≤ 38
  · exact f h₁ h (by omega)
  by_cases h : x ≤ 47
  · exact f h₂ h (by omega)
  by_cases h : x ≤ 55
  · exact f h₃ h (by omega)
  by_cases h : x ≤ 63
  · exact f h₄ h (by omega)
  by_cases h : x ≤ 71
  · exact f h₅ h (by omega)
  exact f h₆ (by omega) (by omega)

end A211384Rounding
#print axioms A211384Rounding.orbit_inset_small
#print axioms A211384Rounding.Prior.orbit_inset_twelve
