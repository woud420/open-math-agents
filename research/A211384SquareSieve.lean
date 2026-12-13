import A211384Strong

/-!
# Sieve for prime squares and higher even powers in A211384

Write H(S,N) for the reciprocal sum over primes in S up to N.
For d>1 let F be the primes p≥3 with d dividing a(p). Let G be the
members of F giving a unit step at some positive even power.

Every q in G avoids both 1 and −1 modulo every p in F, since otherwise
a(p) divides the preceding term of that unit step. The cross sieve gives
#G(N) exp(2 H(F,N)) ≤ C π(N) and exp(2 H(G,N)) ≤ 1+C H(primes,N).
Both inequalities are uniform in d. The first holds more generally if
d divides the term at the power instead of the one at q.
-/

namespace A211384SquareSieve
open Finset Filter PrimeSieve A211384Strong
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1
open scoped Topology

/-- A positive even power of a prime q≥3 gives a unit step and has term divisible by d. -/
def AtPower (d q : ℕ) : Prop :=
  q.Prime ∧ 3 ≤ q ∧ ∃ k : ℕ, 0 < k ∧ d ∣ a (q^(2*k)) ∧ a (q^(2*k)) = a (q^(2*k)-1)+1

/-- The primes q in AtPower whose own term is divisible by d. -/
def AtBase (d q : ℕ) : Prop := AtPower d q ∧ d ∣ a q

noncomputable instance (d q : ℕ) : Decidable (AtPower d q) := Classical.propDecidable _
noncomputable instance (d q : ℕ) : Decidable (AtBase d q) := Classical.propDecidable _

theorem base_iff {d q : ℕ} : AtBase d q ↔ HasFactor d q ∧
    ∃ k : ℕ, 0 < k ∧ a (q^(2*k)) = a (q^(2*k)-1)+1 := by
  constructor
  · rintro ⟨⟨hq,hq3,k,hk,_,hu⟩,hd⟩
    exact ⟨⟨hq,hq3,hd⟩,k,hk,hu⟩
  rintro ⟨⟨hq,hq3,hd⟩,k,hk,hu⟩
  exact ⟨⟨hq,hq3,k,hk,hd.trans (term_dvd (dvd_pow_self _ (by omega : 2*k ≠ 0))),hu⟩,hd⟩

theorem square_mem {d q : ℕ} (hf : HasFactor d q) (hu : a (q^2) = a (q^2-1)+1) :
    AtBase d q :=
  base_iff.mpr ⟨hf,1,by decide,by simpa using hu⟩

theorem divides_before {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (h : q%p = 1 ∨ q%p = p-1) (k : ℕ) :
    p ∣ q^(2*k)-1 := by
  refine dvd_trans ?_ (Nat.pow_sub_one_dvd_pow_sub_one q (dvd_mul_right 2 k))
  rcases h with h|h
  · have he : q ≡ 1 [MOD p] := h.trans (Nat.mod_eq_of_lt hp.one_lt).symm
    have he' := (he.pow 2).symm
    rw [one_pow] at he'
    exact (Nat.modEq_iff_dvd' (Nat.one_le_pow _ _ hq.pos)).mp he'
  have hd : p ∣ q+1 := by
    apply Nat.dvd_of_mod_eq_zero
    rw [← Nat.mod_add_mod,h,Nat.sub_add_cancel hp.one_lt.le,Nat.mod_self]
  have he : q^2-1 = (q+1)*(q-1) := by
    rw [Nat.mul_sub,mul_one,add_mul,one_mul,← sq]
    omega
  rw [he]
  exact dvd_mul_of_dvd_left hd _

theorem cross {d : ℕ} (hd : 1 < d) : Cross true (HasFactor d) (AtPower d) := by
  refine ⟨fun hp => hp.1,fun hp _ => hp.2.1,fun hq => hq.1,?_⟩
  rintro p q ⟨hp,_,hp'⟩ ⟨hq,_,k,_,hq',hu⟩ h
  have hprev := hp'.trans (term_dvd (divides_before hp hq (h.imp_right And.right) k))
  rw [hu,Nat.dvd_add_right hprev] at hq'
  exact hd.ne' (Nat.eq_one_of_dvd_one hq')

theorem self_cross {d : ℕ} (hd : 1 < d) : Cross true (AtBase d) (AtBase d) := by
  refine ⟨fun hp => hp.1.1,fun hp _ => hp.1.2.1,fun hq => hq.1.1,?_⟩
  intro p q hp hq
  exact (cross hd).avoids (base_iff.mp hp).1 hq.1

theorem count :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ d N : ℕ, 1 < d →
      (#(E (AtPower d) N):ℝ) * Real.exp (2*PrimeSieve.harmonic (E (HasFactor d) N)) ≤
        C * #(Pr N) := by
  obtain ⟨C,hC,h⟩ := cross_count
  exact ⟨C,hC,fun _ N hd => h _ _ _ (cross hd) N⟩

theorem weighted :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ d N : ℕ, 1 < d →
      (∑ q ∈ E (AtPower d) N, Real.exp (2*PrimeSieve.harmonic (E (HasFactor d) q)) *
        (1/(q:ℝ))) ≤ C * PrimeSieve.harmonic (Pr N) := by
  obtain ⟨C,hC,h⟩ := cross_sum
  exact ⟨C,hC,fun _ N hd => h _ _ _ (cross hd) N⟩

theorem reciprocal :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ d N : ℕ, 1 < d →
      Real.exp (2*PrimeSieve.harmonic (E (AtBase d) N)) ≤
        1 + C * PrimeSieve.harmonic (Pr N) := by
  obtain ⟨C,hC,h⟩ := cross_exp
  refine ⟨2*C,by positivity,fun d N hd => ?_⟩
  rw [mul_assoc]
  exact h _ _ (self_cross hd) N

end A211384SquareSieve
