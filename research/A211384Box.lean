import Mathlib.NumberTheory.LSeries.WeakPNT
import Mathlib.Tactic

/-!
# Prime boxes from cancellation at fixed nonzero frequencies

The total logarithmic mass follows from the prime number theorem. For the
nonzero frequencies, Cancellation is a hypothesis. We use the unnormalized
Fejér kernel to detect an arc in the fractional parts of p²/t.
-/

noncomputable section
namespace A211384Box

open Finset Filter Topology Complex
open scoped ComplexConjugate

def primes (b c : ℝ) (p : ℕ) : Finset ℕ :=
  ⌊c * p⌋₊.primesLE \ ⌊b * p⌋₊.primesLE

def weight (p t : ℕ) : ℝ := Real.log t / p

def E (x : ℝ) : ℂ := exp (x * (2 * Real.pi * I))

def phase (p t : ℕ) : ℝ := (p : ℝ)^2 / t

def frac (p t : ℕ) : ℝ := ((p^2 % t : ℕ) : ℝ) / t

def Cancellation : Prop :=
  ∀ b c : ℝ, 0 < b → b < c → ∀ h : ℤ, h ≠ 0 →
    Tendsto (fun p : ℕ => ∑ t ∈ primes b c p,
      (weight p t : ℂ) * E (h * phase p t)) atTop (𝓝 0)

theorem prime_mem {b c : ℝ} {p t : ℕ} (hb : 0 < b) (h : t ∈ primes b c p) :
    t.Prime ∧ b * p < t ∧ (t : ℝ) ≤ c * p := by
  rw [primes, Finset.mem_sdiff, Nat.mem_primesLE, Nat.mem_primesLE] at h
  have hc : (0 : ℝ) ≤ c*p := by
    by_contra! hn
    have := Nat.floor_eq_zero.mpr (show c*p < 1 by linarith)
    have := h.1.2.pos
    omega
  refine ⟨h.1.2, ?_, (Nat.le_floor_iff hc).mp h.1.1⟩
  exact lt_of_not_ge (fun h' => h.2 ⟨(Nat.le_floor_iff (by positivity)).mpr h', h.1.2⟩)

private theorem theta_limit {c : ℝ} (hc : 0 < c) :
    Tendsto (fun p : ℕ => Chebyshev.theta (c*p) / p) atTop (𝓝 c) := by
  have h := (Chebyshev.tendsto_theta_div_atTop.comp
    (Tendsto.const_mul_atTop hc (tendsto_natCast_atTop_atTop (R := ℝ)))).mul_const c
  rw [one_mul] at h
  exact h.congr (fun p => by
    simp only [Function.comp_apply]
    rw [mul_comm c, ← div_div, div_mul_cancel₀ _ hc.ne'])

theorem mass {b c : ℝ} (hb : 0 < b) (hc : b < c) :
    Tendsto (fun p : ℕ => ∑ t ∈ primes b c p, weight p t) atTop (𝓝 (c-b)) := by
  apply ((theta_limit (hb.trans hc)).sub (theta_limit hb)).congr
  intro p
  have hle := Nat.primesLE_mono (Nat.floor_mono
    (mul_le_mul_of_nonneg_right hc.le (Nat.cast_nonneg (α := ℝ) p)))
  rw [← sub_div, Chebyshev.theta_eq_sum_primesLE, Chebyshev.theta_eq_sum_primesLE,
    ← sum_sdiff hle, add_sub_cancel_right, sum_div]
  rfl

@[simp] theorem E_zero : E 0 = 1 := by simp [E]

theorem E_add (x y : ℝ) : E (x+y) = E x * E y := by
  simp [E, add_mul, Complex.exp_add]

@[simp] theorem E_nat (n : ℕ) : E n = 1 := by
  simp [E, Complex.exp_nat_mul, Complex.exp_two_pi_mul_I]

@[simp] theorem norm_E (x : ℝ) : ‖E x‖ = 1 := by
  simp [E, Complex.norm_exp]

theorem E_conj (x : ℝ) : conj (E x) = E (-x) := by
  simp [E, ← Complex.exp_conj, map_ofNat]

theorem E_pow (x : ℝ) (i : ℕ) : E x ^ i = E (i*x) := by
  simp only [E, ofReal_mul, ofReal_natCast, mul_assoc, exp_nat_mul]

theorem E_period (x : ℝ) (h : ℤ) : E (h*x) = E x ^ h := by
  simp only [E, ofReal_mul, ofReal_intCast, mul_assoc, exp_int_mul]

theorem E_frac {p t : ℕ} (ht : 0 < t) : E (frac p t) = E (phase p t) := by
  have hd : phase p t = frac p t + ((p^2/t : ℕ) : ℝ) := by
    unfold phase frac
    field_simp
    exact_mod_cast (Nat.mod_add_div (p^2) t).symm
  rw [hd, E_add, E_nat, mul_one]

theorem E_one {x : ℝ} (h : E x = 1) : ∃ n : ℤ, x = n := by
  obtain ⟨n,hn⟩ := Complex.exp_eq_one_iff.mp h
  have hx := mul_right_cancel₀ (show (2 * (Real.pi : ℂ) * I) ≠ 0 by
    exact mul_ne_zero (mul_ne_zero two_ne_zero (ofReal_ne_zero.mpr Real.pi_ne_zero)) I_ne_zero) hn
  exact ⟨n, by exact_mod_cast hx⟩

theorem off_arc {l a u : ℝ} (hl : 0 < l) (ha : l < a) (hu : a < u) (hu' : u < 1) :
    ∃ d : ℝ, 0 < d ∧ ∀ x ∈ Set.Icc (0 : ℝ) 1, x ∉ Set.Ioo l u →
      d ≤ ‖E (x-a) - 1‖ := by
  let S := Set.Icc (0 : ℝ) 1 \ Set.Ioo l u
  have hS : IsCompact S := isCompact_Icc.diff isOpen_Ioo
  have h0 : (0 : ℝ) ∈ S := ⟨⟨le_rfl,zero_le_one⟩, fun h => hl.not_gt h.1⟩
  have hcont : Continuous (fun x : ℝ => ‖E (x-a) - 1‖) := by
    have h' : Continuous (fun x : ℝ => ((x-a : ℝ) : ℂ)) :=
      continuous_ofReal.comp (continuous_id.sub continuous_const)
    exact ((continuous_exp.comp (h'.mul continuous_const)).sub continuous_const).norm
  obtain ⟨x,hx,hmin⟩ := hS.exists_isMinOn ⟨0,h0⟩ hcont.continuousOn
  refine ⟨_, norm_pos_iff.mpr ?_, fun y hy hy' => hmin (show y ∈ S from ⟨hy,hy'⟩)⟩
  intro hzero
  obtain ⟨n,hn⟩ := E_one (sub_eq_zero.mp hzero)
  have h₁ : -1 < (n : ℝ) := by linarith [hx.1.1]
  have h₂ : (n : ℝ) < 1 := by linarith [hx.1.2]
  have hn' : n = 0 := by
    have : (-1 : ℤ) < n := by exact_mod_cast h₁
    have : n < (1 : ℤ) := by exact_mod_cast h₂
    omega
  rw [hn', Int.cast_zero, sub_eq_zero] at hn
  exact hx.2 (by rw [hn]; exact ⟨ha,hu⟩)

def kernel (N : ℕ) (x : ℝ) : ℝ := ‖∑ i ∈ range N, E x ^ i‖ ^ 2

theorem tail_bound {d x : ℝ} (hd : 0 < d) (h : d ≤ ‖E x - 1‖) (N : ℕ) :
    kernel N x ≤ (2/d)^2 := by
  apply pow_le_pow_left₀ (norm_nonneg _)
  apply (le_div_iff₀ hd).mpr
  calc
    _ ≤ ‖∑ i ∈ range N, E x ^ i‖ * ‖E x - 1‖ := mul_le_mul_of_nonneg_left h (norm_nonneg _)
    _ = ‖E x ^ N - 1‖ := by rw [← norm_mul, geom_sum_mul]
    _ ≤ ‖E x ^ N‖ + ‖(1:ℂ)‖ := norm_sub_le ..
    _ = _ := by simp [norm_pow]; norm_num

theorem kernel_expand (N : ℕ) (x : ℝ) :
    (kernel N x : ℂ) = ∑ i ∈ range N, ∑ j ∈ range N, E (((i : ℤ) - j : ℤ)*x) := by
  rw [kernel, ofReal_pow, ← mul_conj', map_sum, sum_mul]
  apply sum_congr rfl
  intro i _
  rw [mul_sum]
  apply sum_congr rfl
  intro j _
  rw [E_pow, E_pow, E_conj, ← E_add]
  push_cast
  congr 1
  ring

def coeff (b c a : ℝ) (h : ℤ) (p : ℕ) : ℂ :=
  ∑ t ∈ primes b c p, (weight p t : ℂ) * E (h*(frac p t-a))

theorem coeff_limit (hcanc : Cancellation) {b c : ℝ} (hb : 0 < b) (hc : b < c)
    (a : ℝ) (h : ℤ) :
    Tendsto (coeff b c a h) atTop (𝓝 (if h = 0 then ((c-b : ℝ) : ℂ) else 0)) := by
  by_cases he : h = 0
  · subst h
    unfold coeff
    simpa [Function.comp_def, ofReal_sum] using
      (continuous_ofReal.tendsto (c-b)).comp (mass hb hc)
  rw [ite_eq_right he]
  have hh := (hcanc b c hb hc h he).mul_const (E (-(h*a)))
  rw [zero_mul] at hh
  apply hh.congr
  intro p
  unfold coeff
  rw [sum_mul]
  apply sum_congr rfl
  intro t ht
  rw [mul_assoc, mul_sub, sub_eq_add_neg, E_add, E_period (frac p t),
    E_frac (prime_mem hb ht).1.pos, ← E_period]

def kernelSum (b c a : ℝ) (N p : ℕ) : ℝ :=
  ∑ t ∈ primes b c p, weight p t * kernel N (frac p t-a)

theorem kernelSum_expand (b c a : ℝ) (N p : ℕ) :
    (kernelSum b c a N p : ℂ) =
      ∑ i ∈ range N, ∑ j ∈ range N, coeff b c a (i-j) p := by
  unfold kernelSum coeff
  simp only [ofReal_sum, ofReal_mul, kernel_expand, mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  rw [sum_comm]

theorem kernelSum_limit (hcanc : Cancellation) {b c : ℝ} (hb : 0 < b) (hc : b < c)
    (a : ℝ) (N : ℕ) :
    Tendsto (kernelSum b c a N) atTop (𝓝 ((N : ℝ) * (c-b))) := by
  have H : Tendsto (fun p : ℕ => (kernelSum b c a N p : ℂ)) atTop
      (𝓝 (((N : ℝ) * (c-b) : ℝ) : ℂ)) := by
    have h := tendsto_finsetSum (range N) (fun i _ =>
      tendsto_finsetSum (range N) (fun j _ => coeff_limit hcanc hb hc a ((i:ℤ)-j)))
    have hs : (∑ i ∈ range N, ∑ j ∈ range N,
        if (i:ℤ)-j=0 then ((c-b : ℝ):ℂ) else 0) = (((N : ℝ) * (c-b) : ℝ) : ℂ) := by
      simp [sub_eq_zero]
      rw [sum_congr rfl (g:=fun _ => (c:ℂ)-b) (fun i hi => ite_eq_left (mem_range.mp hi))]
      simp [mul_sub]
    rw [hs] at h
    exact h.congr fun p => (kernelSum_expand b c a N p).symm
  exact (continuous_re.tendsto _).comp H

theorem hit (hcanc : Cancellation) {b c l a u : ℝ} (hb : 0 < b) (hc : b < c)
    (hl : 0 < l) (ha : l < a) (hu : a < u) (hu' : u < 1) :
    ∀ᶠ p : ℕ in atTop, ∃ t ∈ primes b c p, l < frac p t ∧ frac p t < u := by
  obtain ⟨d,hd,hbound⟩ := off_arc hl ha hu hu'
  obtain ⟨N,hN⟩ := exists_nat_gt ((2/d)^2)
  have hlt := ((mass hb hc).const_mul ((2/d)^2)).eventually_lt
    (kernelSum_limit hcanc hb hc a N) (mul_lt_mul_of_pos_right hN (sub_pos.mpr hc))
  filter_upwards [hlt] with p hp
  by_contra! hmiss
  apply hp.not_ge
  unfold kernelSum
  rw [mul_sum]
  apply sum_le_sum
  intro t ht
  have ht' := (prime_mem hb ht).1
  have hpos : (0 : ℝ) < t := by exact_mod_cast ht'.pos
  have hw : 0 ≤ weight p t :=
    div_nonneg (Real.log_nonneg (by exact_mod_cast ht'.one_le)) (Nat.cast_nonneg p)
  have hfrac : frac p t ∈ Set.Icc (0:ℝ) 1 := by
    unfold frac
    exact ⟨by positivity, le_of_lt ((div_lt_one hpos).mpr (by exact_mod_cast Nat.mod_lt (p^2) ht'.pos))⟩
  have hnot : frac p t ∉ Set.Ioo l u := fun hx => (hmiss t ht hx.1).not_gt hx.2
  rw [mul_comm ((2/d)^2)]
  exact mul_le_mul_of_nonneg_left (tail_bound hd (hbound _ hfrac hnot) N) hw

theorem box (hcanc : Cancellation) {b c l u : ℝ} (hb : 0 < b) (hc : b < c)
    (hl : 0 < l) (hu : l < u) (hu' : u < 1) :
    ∀ᶠ p : ℕ in atTop, ∃ t : ℕ, t.Prime ∧ b*p < t ∧ (t:ℝ) ≤ c*p ∧
      (b*l)*p < (p^2 % t : ℕ) ∧ ((p^2 % t : ℕ) : ℝ) < (c*u)*p := by
  filter_upwards [hit hcanc hb hc hl (show l < (l+u)/2 by linarith)
    (show (l+u)/2 < u by linarith) hu'] with p hp
  obtain ⟨t,ht,hr,hs⟩ := hp
  obtain ⟨htp,hb',hc'⟩ := prime_mem hb ht
  have ht0 : (0:ℝ) < t := by exact_mod_cast htp.pos
  refine ⟨t,htp,hb',hc',?_,?_⟩
  · rw [mul_comm b, mul_assoc]
    exact (mul_lt_mul_of_pos_left hb' hl).trans ((lt_div_iff₀ ht0).mp hr)
  · rw [mul_comm c, mul_assoc]
    exact ((div_lt_iff₀ ht0).mp hs).trans_le
      (mul_le_mul_of_nonneg_left hc' (hl.trans hu).le)

end A211384Box
