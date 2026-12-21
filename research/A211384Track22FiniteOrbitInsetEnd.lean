import A211384Track22FiniteOrbitInsetProducts
import A211384Track22OrbitInsetFree

/-!
# Uniform growth of the exceptional contribution
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem orbit_inset_free_limit (b : ℕ) :
    ∃ w, ∀ n x q z y, Prior n → w ≤ z → 2 ≤ y →
      z*y ≤ q*x → q*x < n → b*a y < cofaceFree q z x := by
  obtain ⟨u,hu⟩ := orbit_inset_products b 1 (by omega)
  obtain ⟨v,hv⟩ := doubling_bound (b*a 16)
  refine ⟨u+v+1,?_⟩
  intro n x q z y h hz hy ht hn
  apply orbit_inset_free_test (by omega)
  by_cases hl : 16 ≤ y
  · have hi := hu n z y h (by omega) (by omega) (by omega)
    rw [Nat.div_one, Nat.mul_comm (a z), ← Nat.mul_assoc] at hi
    exact Nat.lt_of_lt_of_le hi (term_mono ht)
  have hi : 2*z ≤ q*x := by
    rw [Nat.mul_comm]
    exact Nat.le_trans (Nat.mul_le_mul_left _ hy) ht
  have hf : b*a 16 < Q 2 z := Nat.lt_of_not_ge fun hg =>
    (by have := hv n z h (by omega) hg; omega)
  have he := Nat.mul_lt_mul_of_pos_right
    (Nat.lt_of_le_of_lt (Nat.mul_le_mul_left b (term_mono (by omega : y ≤ 16))) hf)
    (positive (by omega : 0 < z))
  rw [quot] at he
  exact Nat.lt_of_lt_of_le he (term_mono hi)

theorem orbit_inset_explicit (hy : 4 ≤ y) (hl : y ≤ x) (hx : 7 ≤ x)
    (ht : y = 4 → 11 ≤ x)
    (hs : OMA.S_oeis_a211384.a ((x-1)*(y-1)) ≤
      2*(OMA.S_oeis_a211384.a x * OMA.S_oeis_a211384.a y)) :
    ∃ p q z : ℕ, p.Prime ∧ q.Prime ∧ (p≠2 ∨ q≠2) ∧
      1<z ∧ p*q*z ≤ (x-1)*(y-1) ∧
      OMA.S_oeis_a211384.a (p*(q*z))/OMA.S_oeis_a211384.a (q*z) <
        OMA.S_oeis_a211384.a (p*z)/OMA.S_oeis_a211384.a z := by
  rw [← a_eq,← a_eq,← a_eq] at hs
  have hn : ¬Prior ((x-1)*(y-1)+1) := fun h =>
    Nat.not_lt_of_le hs (h.orbit_inset_both hy hl hx ht (Nat.lt_succ_self _))
  obtain ⟨p,q,z,hp,hq,ho,hz,he,hd⟩ := prior_iff.mp hn
  exact ⟨p,q,z,hp,hq,ho,hz,by omega,hd⟩

end A211384Rounding
#print axioms A211384Rounding.orbit_inset_free_limit
#print axioms A211384Rounding.orbit_inset_explicit
