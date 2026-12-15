import A211384ScaleGap
import A211384ABCCommonRange

/-!
# Larger spacing between primes on opposite sides of a unit step
-/

namespace A211384Bridge.TwoPrimes
open OMA.S_oeis_a211384 A211384ABC Filter
set_option maxHeartbeats 1500000
set_option exponentiation.threshold 1000

/-- Strengthen the exponent 1601 in the consecutive quotient branch to 401.
The complementary factor k itself satisfies k^401 < p^400. -/
theorem wide_pair :
    ∀ᶠ p : ℕ in atTop, ∀ q k n U V : ℕ, p.Prime → q.Prime → 2≤k →
      n=k*p → n-1=(k-1)*q → a n=a (n-1)+1 → a n=a p*U → a (n-1)=a q*V →
      U=V+1 → k^401<p^400 ∧ p < (q-p)^401 := by
  filter_upwards [A211384Scale.separate,eventually_ge_atTop 3]
    with p hw hp₃ q k n U V hp hq hk hn hn' hu ha hb he
  obtain ⟨hpq,_,hq'⟩ := aligned hp₃ hk hn hn'
  have hx := OMA.A211384.prime_increment _ hp₃ hp
  have hy : 0<a (p-1) := pos _ (by omega)
  obtain ⟨_,hY,_,_,hU,_⟩ := (common hp hq hp₃ (by omega) hk hn hn' hu ha hb).resolve_right
    (by have := Nat.gcd_pos_of_pos_left (a (q-1)) hy;omega)
  have hg := Nat.gcd_pos_of_pos_left (a (q-1)) hy
  have hV := Nat.le_mul_of_pos_left V hg
  have hle : U≤a p := by omega
  have hsmall := Nat.mul_le_mul_left (a p) hle
  rw [←ha,←sq] at hsmall
  have h₀ : k^401 < p^400 := by
    have hn₀ : p*k=n := by rw [mul_comm,←hn]
    apply hw k k (by omega) le_rfl
    · rwa [hn₀]
    rw [hn₀]
    omega
  refine ⟨h₀,?_⟩
  have h₁ := Nat.pow_le_pow_left (show p ≤ k*(q-p) by omega) 401
  rw [mul_pow] at h₁
  have h₂ := h₁.trans_lt (Nat.mul_lt_mul_of_pos_right h₀ (pow_pos
    (show 0<q-p by omega) 401))
  rw [show 401=400+1 by decide,pow_succ p] at h₂
  exact Nat.lt_of_mul_lt_mul_left h₂

end A211384Bridge.TwoPrimes

#print axioms A211384Bridge.TwoPrimes.wide_pair
