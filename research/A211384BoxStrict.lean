import A211384BoxCorr
import A211384BoxSplit
import A211384BoxLimit

/-!
# Eventual strict square growth for the greedy sequence A211384

Vaughan's decomposition, the two short sum estimates, and the block
second moment give cancellation of the reciprocal phase on primes.
The four prime witnesses therefore exist at every sufficiently large
index. The result has no effective threshold.
-/

noncomputable section
namespace A211384Vaughan
open Finset Filter Topology ArithmeticFunction A211384Box
open OMA.S_oeis_a211384

set_option maxHeartbeats 1800000

theorem triangle_bound {b c : ℝ} {h : ℤ} {p K : ℕ}
    (hb : 0 < b) (hc : b < c) (hh : h ≠ 0) (hK : 0 < K) (hp : K^20 ≤ p)
    (δ : ℕ) {f g : ℕ → ℝ}
    (hf : moment ⌊c*p⌋₊ f ≤ budget c p ^ 4) (hg : moment ⌊c*p⌋₊ g ≤ budget c p ^ 4) :
    ‖triangle b c h p K δ f g‖^2 ≤
      2*c*(c+2*typeIIConstant b c (max c 1) h) * (budget c p ^ 8 / K) := by
  have hc' := hb.trans hc
  have ht := typeIIConstant_nonneg hb hc (le_max_right c 1) h
  apply normalized hc' (by positivity) ((pow_pos hK 20).trans_le hp)
    hf hg (moment_nonneg _ _)
  exact cauchy_blocks hK (Nat.floor_le (by positivity))
    f g (X b c h p K δ g) (fun j _ => block_bound hb hc hh hK hp g j)
    (X_zero b c h p K δ g)

theorem long_vanishes : Vanishes (fun p => scale p ^ 2) longMu (fun u => high u Λ) := by
  intro b c hb hc h hh
  let D := 2*c*(c+2*typeIIConstant b c (max c 1) h)
  have hc' := hb.trans hc
  have t₀ := normalized_limit (D:=D) hc'
    (fun p => triangle b c h p (scale p) 0 (longMu (scale p^2)) (high (scale p^2) Λ)) (by
      filter_upwards [scale_pos,floor_pos c hc'] with p hK hN
      exact triangle_bound hb hc hh hK (scale_le p) 0
        (longMu_budget _ hN) (high_budget _ hN))
  have t₁ := normalized_limit (D:=D) hc'
    (fun p => triangle b c h p (scale p) 1 (high (scale p^2) Λ) (longMu (scale p^2))) (by
      filter_upwards [scale_pos,floor_pos c hc'] with p hK hN
      exact triangle_bound hb hc hh hK (scale_le p) 1
        (high_budget _ hN) (longMu_budget _ hN))
  simpa only [long_split, zero_add] using t₀.add t₁

theorem estimates : Estimates (fun p => scale p ^ 2) :=
  ⟨cutoff,log_vanishes,pair_vanishes,long_vanishes⟩

theorem prime_cancellation : Cancellation := toCancellation estimates

theorem prime_square_strict : ∀ᶠ p : ℕ in atTop, p.Prime → a p ^ 2 < a (p^2) :=
  strict estimates

theorem finite_exceptions : {p : ℕ | p.Prime ∧ a (p^2) ≤ a p ^ 2}.Finite := by
  obtain ⟨N,hN⟩ := eventually_atTop.1 prime_square_strict
  exact (Set.finite_Iio N).subset fun p hp => by
    exact lt_of_not_ge fun h => hp.2.not_gt (hN p h hp.1)

end A211384Vaughan
