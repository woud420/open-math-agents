import A211384VonMangoldt

/-!
# Vaughan's identity in the fixed-frequency problem

All products of arithmetic functions below are Dirichlet convolutions.
The two Type I sums have left factors supported on [1,U] and [1,U²].
The two factors of the Type II sum vanish on [0,U].
-/

noncomputable section
namespace A211384Vaughan

open Finset Filter Topology ArithmeticFunction A211384Box
open scoped ArithmeticFunction.Moebius ArithmeticFunction.zeta

set_option maxHeartbeats 1200000

def low (U : ℕ) (f : ArithmeticFunction ℝ) : ArithmeticFunction ℝ :=
  ⟨fun n => if n ≤ U then f n else 0, by simp⟩

def high (U : ℕ) (f : ArithmeticFunction ℝ) : ArithmeticFunction ℝ := f - low U f

def smallMu (U : ℕ) := low U μ
def smallPair (U : ℕ) := smallMu U * low U Λ
def longMu (U : ℕ) : ArithmeticFunction ℝ := high U μ * ζ

theorem identity (U : ℕ) :
    Λ = low U Λ + smallMu U * log - smallPair U * ζ + longMu U * high U Λ := by
  unfold longMu smallPair smallMu high
  rw [← vonMangoldt_mul_zeta,sub_mul,coe_moebius_mul_coe_zeta]
  ring

theorem low_zero {n U : ℕ} (f : ArithmeticFunction ℝ) (h : U < n) :
    low U f n = 0 := ite_eq_right h.not_ge

theorem high_zero {n U : ℕ} (f : ArithmeticFunction ℝ) (h : n ≤ U) :
    high U f n = 0 := by
  change f n - (if n ≤ U then f n else 0) = 0
  rw [ite_eq_left h,sub_self]

theorem smallPair_zero {n U : ℕ} (h : U^2 < n) : smallPair U n = 0 := by
  rw [smallPair,ArithmeticFunction.mul_apply]
  apply sum_eq_zero
  rintro ⟨i,j⟩ hij
  have he : i*j=n := (Nat.mem_divisorsAntidiagonal.mp hij).1
  change low U μ i * low U Λ j = 0
  by_cases hi : i ≤ U
  · have hj : U < j := by
      by_contra! hj
      have := Nat.mul_le_mul hi hj
      rw [sq] at h
      omega
    rw [low_zero _ hj,mul_zero]
  rw [low_zero _ (lt_of_not_ge hi),zero_mul]

theorem longMu_zero {n U : ℕ} (h : n ≤ U) : longMu U n = 0 := by
  unfold longMu
  rw [coe_mul_zeta_apply]
  apply sum_eq_zero
  intro i hi
  exact high_zero _ ((Nat.le_of_dvd (Nat.pos_of_ne_zero (Nat.mem_divisors.mp hi).2)
    (Nat.mem_divisors.mp hi).1).trans h)

theorem smallMu_bound (U n : ℕ) : |smallMu U n| ≤ 1 := by
  change |if n ≤ U then (μ n : ℝ) else 0| ≤ 1
  split
  · exact_mod_cast abs_moebius_le_one
  simp

theorem smallPair_bound (U n : ℕ) : |smallPair U n| ≤ Real.log n := by
  rw [smallPair,mul_comm,ArithmeticFunction.mul_apply,
    Nat.sum_divisorsAntidiagonal (fun i j => low U Λ i * smallMu U j),← vonMangoldt_sum]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  apply sum_le_sum
  intro i hi
  rw [abs_mul]
  change |if i ≤ U then Λ i else 0| * |smallMu U (n/i)| ≤ Λ i
  split
  · rw [abs_of_nonneg vonMangoldt_nonneg]
    exact mul_le_of_le_one_right vonMangoldt_nonneg (smallMu_bound ..)
  simp

theorem longMu_bound (U n : ℕ) : |longMu U n| ≤ n.divisors.card := by
  unfold longMu
  rw [coe_mul_zeta_apply]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  have h : ∀ i ∈ n.divisors, |high U μ i| ≤ (1:ℝ) := by
    intro i hi
    by_cases hi' : i ≤ U
    · rw [high_zero _ hi']; simp
    change |(μ i : ℝ) - low U μ i| ≤ 1
    rw [low_zero _ (lt_of_not_ge hi'),sub_zero]
    exact_mod_cast abs_moebius_le_one
  simpa using Finset.sum_le_sum h

theorem wave_split {U p : ℕ} {b : ℝ} (c : ℝ) (h : ℤ) (hs : U ≤ ⌊b*p⌋₊) :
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

end A211384Vaughan
