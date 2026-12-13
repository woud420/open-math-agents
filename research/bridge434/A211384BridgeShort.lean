import A211384BridgePrune
import A211384BoxConclusion

/-!
# Low-multiplicity primes on a short last interval

If A = a(p²) and A − C < a(p)² for C = a(p(p−1)), the full mass bound
survives replacing the excluded factor a(p)a(p−1) by C. It also survives
discarding every prime divisor of any Z with Z^400 ≤ A and all primes
at most (log₄ A)/400, at a cost of a factor of two in the exponent.
-/

namespace A211384Bridge
open OMA.S_oeis_a211384 A211384LowMass A211384Research Filter

set_option maxHeartbeats 1400000
set_option exponentiation.threshold 500

theorem short_endpoint (D : ℕ) :
    ∀ᶠ p : ℕ in atTop, p.Prime → a (p^2) = a (p^2-1)+1 →
      let A := a (p^2)
      let B := a (p^2-1)
      let C := a (p*(p-1))
      A - C < (a p)^2 →
        A = C + a p ∧ (p^D * a p)^2 < A ∧
        (∃ H : ℕ, A = a p * (a (p-1)*H+1) ∧ p^(2*D) < H) ∧
        A < mass (A*B) C 6 ^ 100 ∧
        ∀ Z : ℕ, 0 < Z → Z^400 ≤ A →
          A < (∏ r ∈ remaining A B C 6 Z, r)^200 := by
  filter_upwards [A211384Vaughan.large_or_short D,eventual_mass,eventually_ge_atTop 3]
    with p hw hm hp3 hp hu A B C hsmall
  have ha : 0 < A := positive _ (pow_pos hp.pos 2)
  have hc : 0 < C := positive _ (Nat.mul_pos hp.pos (show 0 < p-1 by omega))
  obtain ⟨h₁,h₂,h₃⟩ := (hw hp hu).resolve_left hsmall.not_ge
  have h₄ : A = C + a p := by
    change A-C = a p at h₁
    have h₅ := positive p hp.pos
    omega
  have h₆ : A < mass (A*B) C 6 ^ 100 := by
    unfold C
    rw [← A211384LowMass.short hp hp3 hu h₄]
    exact (hm hp hu).2
  exact ⟨h₄,h₂,h₃,h₆,fun _ hz hz' => prune ha hc hz hz' h₆⟩

end A211384Bridge

#print axioms A211384Bridge.both
#print axioms A211384Bridge.square_alternatives
#print axioms A211384Bridge.short_endpoint
