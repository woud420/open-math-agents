import Mathlib.NumberTheory.SumPrimeReciprocals
import A211384SuperTriplePlateauLayer

/-!
# Selecting indices with a small totient ratio
-/
namespace SuperGrowth.Triple
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 Filter
set_option maxHeartbeats 3500000
set_option maxRecDepth 24000

variable {p q r x y z d N G C l B t : ℕ}

namespace Walk
variable {n k u v i D : ℕ}

open Finset

theorem reciprocal (s : Finset Nat.Primes) :
    let k := ∏ p ∈ s, p.val
    (k.totient:ℝ) * (1 + ∑ p ∈ s, 1 / (p.val:ℝ)) ≤ (k:ℝ) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert p s hps ih =>
    let k := ∏ q ∈ s, q.val
    have h₀ : ¬ p.val ∣ k := by
      intro hd
      obtain ⟨q,hq,h⟩ := (p.property.prime.dvd_finsetProd_iff
        (fun q : Nat.Primes => q.val)).mp hd
      have he : p=q := Subtype.ext ((Nat.prime_dvd_prime_iff_eq p.property q.property).mp h)
      exact hps (he ▸ hq)
    let S := ∑ q ∈ s, 1 / (q.val:ℝ)
    have hp : 0<(p.val:ℝ) := by exact_mod_cast p.property.pos
    have hs : 0 ≤ S := sum_nonneg fun q _ => by positivity
    have hl : ((p.val:ℝ)-1) * (1 + (1/p.val + S)) ≤ p.val*(1+S) := by
      field_simp
      nlinarith
    simp only [prod_insert hps,sum_insert hps]
    rw [Nat.totient_mul_of_prime_of_not_dvd p.property h₀, Nat.cast_mul,
      Nat.cast_sub (show 1 ≤ p.val from p.property.pos), Nat.cast_one, Nat.cast_mul]
    change ((p.val:ℝ)-1) * k.totient * (1+(1/p.val + S)) ≤ p.val * (k:ℝ)
    rw [mul_comm _ (k.totient:ℝ),mul_assoc]
    exact (mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg k.totient)).trans
      (by rw [mul_left_comm]; exact mul_le_mul_of_nonneg_left ih hp.le)

theorem dense : Plateau.DenseIndices := by
  intro D
  obtain ⟨s,hs⟩ : ∃ s : Finset Nat.Primes,
      ((4*D+1:ℕ):ℝ) < ∑ p ∈ s, 1 / (p.val:ℝ) := by
    by_contra! h
    exact Nat.Primes.not_summable_one_div (summable_of_sum_le
      (fun p => by change 0 ≤ 1 / (p.val:ℝ); positivity) h)
  let k := ∏ q ∈ s, q.val
  have hk : 0<k := prod_pos fun p _ => p.property.pos
  have ht := Nat.totient_pos.mpr hk
  have hh : k.totient * (4*D+1) < k := by
    have h := (mul_lt_mul_of_pos_left (hs.trans_le (le_add_of_nonneg_left zero_le_one))
      (by exact_mod_cast ht : 0 < (k.totient:ℝ))).trans_le (reciprocal s)
    exact_mod_cast h
  refine ⟨k,?_,?_⟩
  · exact (show 2≤ k.totient * (4*D+1)+1 by nlinarith).trans hh
  nlinarith

end Walk

end SuperGrowth.Triple
#print axioms SuperGrowth.Triple.Walk.reciprocal
#print axioms SuperGrowth.Triple.Walk.dense
