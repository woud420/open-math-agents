import A211384Track22FiniteOrbitInsetEnd
import A211384Track22OrbitLayerTail
import A211384Track22FiniteOrbitSourceEdge

/-!
# Uniform residual growth with a fixed denominator
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem orbit_layer_free_limit (b k : ℕ) (hk : 0 < k) :
    ∃ w, ∀ n x q z y, Prior n → w ≤ z → 2*k ≤ y →
      z*y ≤ k*(q*x) → q*x < n → b*a y < cofaceFree q z x := by
  obtain ⟨u,hu⟩ := orbit_inset_products b k hk
  obtain ⟨v,hv⟩ := doubling_bound (b*a (16*k))
  refine ⟨u+v+1,?_⟩
  intro n x q z y h hz hy ht hn
  apply orbit_inset_free_test (by omega)
  by_cases hl : 16*k ≤ y
  · have hi := hu n z y h (by omega) hl (Nat.le_trans ht (Nat.mul_le_mul_left k hn.le))
    rw [Nat.mul_comm (a z), ← Nat.mul_assoc] at hi
    have he : z*y/k ≤ q*x := by
      apply Nat.le_of_mul_le_mul_left _ hk
      exact Nat.le_trans (Nat.mul_div_le _ _) ht
    exact Nat.lt_of_lt_of_le hi (term_mono he)
  have hi : 2*z ≤ q*x := by
    apply Nat.le_of_mul_le_mul_left _ hk
    rw [show k*(2*z) = z*(2*k) by ac_rfl]
    exact Nat.le_trans (Nat.mul_le_mul_left _ hy) ht
  have hf : b*a (16*k) < Q 2 z := Nat.lt_of_not_ge fun hg =>
    (by have := hv n z h (by omega) hg; omega)
  have he := Nat.mul_lt_mul_of_pos_right
    (Nat.lt_of_le_of_lt (Nat.mul_le_mul_left b (term_mono (by omega : y ≤ 16*k))) hf)
    (positive (by omega : 0 < z))
  rw [quot] at he
  exact Nat.lt_of_lt_of_le he (term_mono hi)

end A211384Rounding
#print axioms A211384Rounding.orbit_layer_free_limit
