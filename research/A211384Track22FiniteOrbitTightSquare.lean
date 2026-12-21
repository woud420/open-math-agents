import A211384Track22FiniteOrbitTightSource

/-!
# Either a quadratic final rise or constraints on every switch at a prime square
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem orbit_tight_square (hp : p.Prime) (hl : 3 ≤ p)
    (hu : OMA.S_oeis_a211384.a (p*p) = OMA.S_oeis_a211384.a (p*p-1)+1) :
    a ((p-1)*p)+a p*a p ≤ a (p*p) ∨
    ∀ t q, 0 < t → p < q → q.Prime → (p-1)*p ≤ t*(q-1) → t*q < p*p →
      orbitBlockTest p t q (a (p*p)) ∧
      (∀ r m, r-1 ≤ 2*q → r-1-q ≤ m →
        (a p-1)*a (q-1)+a p < a (p*p) → a (p*p) ≤ (a p-1)*a (r-1)+a p →
        (m+1)*(a p-1) ≤ orbitStepWeight t q*a (q-1) →
        ∃ i, q < i ∧ i < r ∧ (∃ d e, d ∈ primeRows i ∧ e ∈ primeRows i ∧ d ≠ e) ∧
          ∀ d ∈ primeRows i, m < (r-1-q)*orbitTightRest i d) := by
  rw [← a_eq, ← a_eq] at hu
  rcases orbit_square_gap (prime_iff.mpr hp) hl hu with h|h
  · right
    intro t q ht hh hq hs hr
    have he := prime_step (prime_iff.mpr hq) (by omega)
    refine ⟨orbit_block_test hl h ⟨hh,he,hs,hr⟩ ht,?_⟩
    intro r m hv hm hbig hsmall hd
    exact h.sources hs hr (term_mono (by omega)) he (by omega) ht hbig hsmall hd hv hm
  exact Or.inl h

end A211384Rounding
#print axioms A211384Rounding.orbit_tight_square
