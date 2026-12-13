import A211384Box

/-!
# Cancellation over the primes from a von Mangoldt sum

The difference has size o(p) before normalization, uniformly for any
phases of absolute value one. The two unweighted estimates used here
are the prime number theorem for ψ and θ.
-/

noncomputable section
namespace A211384Vaughan

open Finset Filter Topology ArithmeticFunction A211384Box
open scoped ArithmeticFunction.Moebius ArithmeticFunction.zeta

def band (b c : ℝ) (p : ℕ) : Finset ℕ :=
  Icc 0 ⌊c*p⌋₊ \ Icc 0 ⌊b*p⌋₊

def wave (b c : ℝ) (h : ℤ) (p : ℕ) (f : ArithmeticFunction ℝ) : ℂ :=
  ∑ t ∈ band b c p, ((f t / p : ℝ) : ℂ) * E (h * phase p t)

def VonMangoldtCancellation : Prop :=
  ∀ b c : ℝ, 0 < b → b < c → ∀ h : ℤ, h ≠ 0 →
    Tendsto (fun p : ℕ => wave b c h p Λ) atTop (𝓝 0)

theorem prime_filter (b c : ℝ) (p : ℕ) :
    primes b c p = (band b c p).filter Nat.Prime := by
  apply Finset.ext
  intro t
  rw [primes, band, Finset.mem_sdiff, Nat.mem_primesLE, Nat.mem_primesLE,
    mem_filter, Finset.mem_sdiff, Finset.mem_Icc, Finset.mem_Icc]
  simp only [Nat.zero_le,true_and]
  tauto

theorem psi_band {b c : ℝ} (hc : b < c) (p : ℕ) :
    ∑ t ∈ band b c p, Λ t = Chebyshev.psi (c*p) - Chebyshev.psi (b*p) := by
  have hs : Icc 0 ⌊b*p⌋₊ ⊆ Icc 0 ⌊c*p⌋₊ := Icc_subset_Icc_right
    (Nat.floor_mono (mul_le_mul_of_nonneg_right hc.le (by positivity)))
  rw [Chebyshev.psi_eq_sum_Icc, Chebyshev.psi_eq_sum_Icc, band, eq_sub_iff_add_eq,
    sum_sdiff hs]

theorem error {b c : ℝ} (hc : b < c) (h : ℤ) (p : ℕ) :
    ‖wave b c h p Λ - ∑ t ∈ primes b c p, (weight p t : ℂ)*E (h*phase p t)‖ ≤
      (Chebyshev.psi (c*p) - Chebyshev.psi (b*p))/p -
        ∑ t ∈ primes b c p, weight p t := by
  let f := fun t : ℕ => Λ t / p
  let g := fun t : ℕ => (f t : ℂ)*E (h*phase p t)
  have hs : primes b c p ⊆ band b c p := by rw [prime_filter]; exact filter_subset ..
  have he : ∀ t ∈ primes b c p, f t = weight p t := by
    intro t ht
    rw [prime_filter] at ht
    unfold f weight
    rw [vonMangoldt_apply_prime (mem_filter.mp ht).2]
  have hg : ∑ t ∈ primes b c p, (weight p t : ℂ)*E (h*phase p t) =
      ∑ t ∈ primes b c p, g t := by
    apply sum_congr rfl
    intro t ht
    rw [← he t ht]
  have hf := sum_congr (s₁ := primes b c p) rfl he
  rw [hg,← hf,← psi_band hc p,Finset.sum_div]
  change ‖(∑ t ∈ band b c p, g t) - ∑ t ∈ primes b c p, g t‖ ≤
    (∑ t ∈ band b c p, f t) - ∑ t ∈ primes b c p, f t
  rw [← sum_sdiff_eq_sub hs,← sum_sdiff_eq_sub hs]
  apply (norm_sum_le _ _).trans
  refine sum_le_sum fun t _ => ?_
  have hpos : 0 ≤ f t := div_nonneg vonMangoldt_nonneg (by positivity)
  simp [g,Real.norm_of_nonneg hpos]

theorem psi_limit {c : ℝ} (hc : 0 < c) :
    Tendsto (fun p : ℕ => Chebyshev.psi (c*p) / p) atTop (𝓝 c) := by
  have h := (Chebyshev.tendsto_psi_div_atTop.comp
    (Tendsto.const_mul_atTop hc (tendsto_natCast_atTop_atTop (R := ℝ)))).mul_const c
  rw [one_mul] at h
  exact h.congr (fun p => by
    simp only [Function.comp_apply]
    rw [mul_comm c, ← div_div, div_mul_cancel₀ _ hc.ne'])

theorem cancellation (hΛ : VonMangoldtCancellation) : Cancellation := by
  intro b c hb hc h hh
  have he := ((psi_limit (hb.trans hc)).sub (psi_limit hb)).sub (mass hb hc)
  rw [sub_self] at he
  have hz : Tendsto (fun p : ℕ => wave b c h p Λ -
      ∑ t ∈ primes b c p, (weight p t : ℂ)*E (h*phase p t)) atTop (𝓝 0) := by
    refine squeeze_zero_norm (fun p => ?_) he
    simpa only [sub_div] using error hc h p
  have ht := (hΛ b c hb hc h hh).sub hz
  simpa only [sub_sub_cancel, sub_zero] using ht

end A211384Vaughan
