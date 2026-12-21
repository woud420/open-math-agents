import A211384Track22FiniteOrbitMeshSquare
import A211384Track22OrbitInsetAbsorb
import A211384Track22FiniteDoubling

/-!
# Unbounded growth at the predecessor product before a quotient decrease
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem orbit_inset_limit (b : Nat) :
    ∃ w, ∀ n x, Prior n → w ≤ x → x*(x-1) < n →
      b*(a x*a x) < a (x*(x-1)) := by
  obtain ⟨u,hu⟩ := doubling_bound (6*b)
  let k := u+2
  obtain ⟨t,ht⟩ := doubling_bound (orbitInsetCap k)
  refine ⟨orbitInsetCap k+2*t+3,?_⟩
  intro n x h hx hn
  have hv := Nat.le_mul_of_pos_right x (by omega : 0 < x-1)
  refine h.orbit_inset_absorb (by unfold k; omega : 2 ≤ k) (by omega) hn ?_ ?_
  · intro v he
    exact Nat.lt_of_not_ge fun hg => (by have := ht n v h (by omega) hg;omega)
  intro v hi hl
  exact Nat.lt_of_not_ge fun hg => (by have := hu n v h hl hg;unfold k at hi;omega)

theorem orbit_inset_failure (hx : 5 ≤ x)
    (hs : OMA.S_oeis_a211384.a (x*(x-1)) ≤
      2*(OMA.S_oeis_a211384.a x * OMA.S_oeis_a211384.a x)) :
    ∃ p q z : ℕ, p.Prime ∧ q.Prime ∧ (p≠2 ∨ q≠2) ∧
      1<z ∧ p*q*z ≤ x*(x-1) ∧
      OMA.S_oeis_a211384.a (p*(q*z))/OMA.S_oeis_a211384.a (q*z) <
        OMA.S_oeis_a211384.a (p*z)/OMA.S_oeis_a211384.a z := by
  rw [← a_eq,← a_eq] at hs
  have hn : ¬Prior (x*(x-1)+1) := fun h =>
    Nat.not_lt_of_le hs (h.orbit_inset_square hx (Nat.lt_succ_self _))
  obtain ⟨p,q,z,hp,hq,ho,hz,hl,hd⟩ := prior_iff.mp hn
  exact ⟨p,q,z,hp,hq,ho,hz,by omega,hd⟩

end A211384Rounding
#print axioms A211384Rounding.orbit_inset_limit
#print axioms A211384Rounding.orbit_inset_failure
