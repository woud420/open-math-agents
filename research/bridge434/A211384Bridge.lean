import A211384ABCMass
import A211384BoxStrict
import A211384LowEvent

/-!
# Distinct primes of bounded multiplicity at a square unit step

This combines the strict growth theorem, the abc estimate and the
rounding-factor decomposition in a single Lean 4.34.1 environment.
-/

namespace A211384Bridge
open OMA.S_oeis_a211384 A211384LowMass A211384Research Filter

theorem eventual_mass :
    ∀ᶠ p : ℕ in atTop, p.Prime → a (p^2) = a (p^2-1)+1 →
      (a p)^2 < a (p^2) ∧
      a (p^2) < mass (a (p^2)*a (p^2-1)) (a p*a (p-1)) 6 ^ 100 := by
  filter_upwards [A211384Vaughan.prime_square_strict,A211384ABC.eventually_mass]
    with p hs hm hp hu
  exact ⟨hs hp,(hm hp hu).resolve_left (fun h => (hs hp).ne h.2.symm)⟩

theorem logarithmic :
    ∀ᶠ p : ℕ in atTop, p.Prime → a (p^2) = a (p^2-1)+1 →
      let N := p^2-1
      let T := a (p^2)*a N
      ∃ H r : ℕ, 1 < H ∧ a (p^2) = a p*(a (p-1)*H+1) ∧
        a (p^2) < 4^(100*r) ∧ r.Prime ∧ ¬r ∣ a p*a (p-1) ∧
        0 < T.factorization r ∧ T.factorization r ≤ 6 ∧
        (r ∣ a (p-1)*H+1 ∨ ∃ d ∈ eligible p, r ∣ round d ∧ ¬r ∣ before N d ∧
          (r-1) * modulus d ≤ a (d-1)) :=
  A211384LowMass.eventual_logarithmic A211384Vaughan.prime_square_strict
    A211384ABC.eventually_mass

theorem superpolynomial_mass (j : ℕ) :
    ∀ᶠ p : ℕ in atTop, p.Prime → a (p^2) = a (p^2-1)+1 →
      p^j < mass (a (p^2)*a (p^2-1)) (a p*a (p-1)) 6 := by
  filter_upwards [eventual_mass,SuperGrowth.superpolynomial (j*100)] with p hm hl hp hu
  have h₀ : a p < a (p^2) := A211384ABC.increasing (by nlinarith [hp.one_lt])
  by_contra! h
  have h₁ := Nat.pow_le_pow_left h 100
  rw [← pow_mul] at h₁
  exact (hl.trans (h₀.trans (hm hp hu).2)).not_ge h₁

end A211384Bridge

#print axioms A211384Vaughan.prime_square_strict
#print axioms A211384ABC.eventually_mass
#print axioms A211384Bridge.eventual_mass
#print axioms A211384Bridge.logarithmic
#print axioms A211384Bridge.superpolynomial_mass
