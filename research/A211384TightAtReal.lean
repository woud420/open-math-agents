import A211384BoxStrict

/-!
# Real frequencies in the finite Vaughan estimates

The real shift moves a prescribed remainder to zero across the whole
band. These are the finite identities and bounds of the corresponding
integer-frequency files, with the frequency allowed to be real.
-/

noncomputable section
namespace A211384Tight
open A211384Box A211384Vaughan Finset ArithmeticFunction
open scoped ComplexConjugate ArithmeticFunction.zeta
set_option maxHeartbeats 1200000

def wave (b c : ℝ) (h : ℝ) (p : ℕ) (f : ArithmeticFunction ℝ) : ℂ :=
  ∑ t ∈ band b c p, ((f t / p : ℝ) : ℂ) * E (h * phase p t)

theorem error {b c : ℝ} (hc : b < c) (h : ℝ) (p : ℕ) :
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

theorem wave_split {U p : ℕ} {b : ℝ} (c : ℝ) (h : ℝ) (hs : U ≤ ⌊b*p⌋₊) :
    wave b c h p Λ =
      wave b c h p (smallMu U * log) - wave b c h p (smallPair U * ζ) +
        wave b c h p (longMu U * high U Λ) := by
  unfold wave
  rw [← sum_sub_distrib,← sum_add_distrib]
  refine sum_congr rfl fun n hn => ?_
  have hl : U < n := lt_of_not_ge fun h' => (Finset.mem_sdiff.mp hn).2
    (mem_Icc.mpr ⟨by omega,h'.trans hs⟩)
  have hv := congrArg (fun f : ArithmeticFunction ℝ => f n) (identity U)
  change Λ n = low U Λ n + (smallMu U * log) n - (smallPair U * ζ) n +
    (longMu U * high U Λ) n at hv
  rw [low_zero _ hl,zero_add] at hv
  rw [hv]
  simp only [add_div,sub_div,Complex.ofReal_add,Complex.ofReal_sub,sub_mul,add_mul]

def bilinear (b c : ℝ) (h : ℝ) (p : ℕ) (f g : ArithmeticFunction ℝ) : ℂ :=
  ∑ z ∈ region b c p,
    ((f z.1*g z.2 / p : ℝ) : ℂ) * E (h * phase p (z.1*z.2))

theorem wave_mul (b c : ℝ) (h : ℝ) (p : ℕ) (f g : ArithmeticFunction ℝ) :
    wave b c h p (f*g) = bilinear b c h p f g := by
  have hmap : ∀ z ∈ region b c p, z.1*z.2 ∈ band b c p := fun _ hz =>
    (mem_filter.mp hz).2
  unfold wave bilinear
  rw [← sum_fiberwise_of_maps_to (s:=region b c p) (t:=band b c p) (g:=fun z => z.1*z.2) hmap]
  refine sum_congr rfl fun t ht => ?_
  rw [fibers ht,ArithmeticFunction.mul_apply,Finset.sum_div,Complex.ofReal_sum,Finset.sum_mul]
  refine sum_congr rfl fun z hz => ?_
  rw [(Nat.mem_divisorsAntidiagonal.mp hz).1]

theorem row_sum (b c : ℝ) (h : ℝ) (p : ℕ) (f g : ArithmeticFunction ℝ) :
    bilinear b c h p f g =
      ∑ d ∈ Ioc 0 ⌊c*p⌋₊, ((f d / p : ℝ) : ℂ) *
        ∑ m ∈ Ico (lower b p d) (lower c p d), (g m:ℂ)*E (h*phase p (d*m)) := by
  unfold bilinear region
  rw [sum_filter, sum_product]
  refine sum_congr rfl fun d hd => ?_
  rw [← rows (mem_Ioc.mp hd).1, sum_filter, mul_sum]
  apply sum_congr rfl
  intro m hm
  simp only
  split
  · push_cast
    ring
  simp

theorem rows_le {b c : ℝ} {h : ℝ} {p K : ℕ} (hp : 0 < p) (hk : 0 < K)
    {f g : ArithmeticFunction ℝ} {C : ℝ} (hc : 0 ≤ C)
    (he : ∀ d ∈ Ioc 0 ⌊c*p⌋₊, f d ≠ 0 →
      |f d| * ‖∑ m ∈ Ico (lower b p d) (lower c p d),
        (g m:ℂ)*E (h*phase p (d*m))‖ ≤ budget c p * (C * p / ((d:ℝ)*K))) :
    ‖bilinear b c h p f g‖ ≤ C * budget c p ^ 2 / K := by
  rw [row_sum]
  have hB := budget_pos c p
  apply (norm_sum_le ..).trans
  calc
    _ ≤ ∑ d ∈ Ioc 0 ⌊c*p⌋₊, (C * budget c p / K) * (d:ℝ)⁻¹ := by
      apply sum_le_sum
      intro d hd
      have hd₀ := (mem_Ioc.mp hd).1
      rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_div, Nat.abs_cast, div_mul_eq_mul_div]
      by_cases hz : f d = 0
      · rw [hz,abs_zero,zero_mul,zero_div]
        positivity
      apply le_trans (div_le_div_of_nonneg_right (he d hd hz) (by positivity))
      exact le_of_eq (by field_simp)
    _ ≤ C * budget c p ^ 2 / K := by
      rw [← mul_sum]
      apply le_trans (mul_le_mul_of_nonneg_left (budget_harmonic c p) (by positivity))
      exact le_of_eq (by ring)

theorem phase_mul (h : ℝ) (p d m : ℕ) :
    h * phase p (d*m) = (h * (p:ℝ)^2 / d) / m := by
  rw [phase, Nat.cast_mul, div_div, mul_div_assoc]

def difference (h : ℝ) (p d e : ℕ) : ℝ :=
  h * (p:ℝ)^2 * ((e:ℝ)-d) / ((d:ℝ)*e)

theorem cross_phase (h : ℝ) (p m : ℕ) {d e : ℕ} (hd : 0 < d) (he : d < e) :
    E (h * phase p (d*m)) * conj (E (h * phase p (e*m))) =
      E (difference h p d e / m) := by
  have he' := hd.trans he
  rw [E_conj, ← E_add, ← sub_eq_add_neg, phase_mul, phase_mul, ← sub_div]
  unfold difference
  congr 2
  field_simp

end A211384Tight
