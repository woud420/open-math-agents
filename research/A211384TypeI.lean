import A211384Weights
import A211384BoxTypeI

/-!
# Type I estimates with the full range of divisors

The two short sums in Vaughan's decomposition each cost at most
C (1+log(⌊cp⌋+1))² / K after normalization.
-/

noncomputable section
namespace A211384Vaughan

open Finset Filter Topology ArithmeticFunction A211384Box
open scoped ArithmeticFunction.zeta
set_option maxHeartbeats 1400000

def budget (c : ℝ) (p : ℕ) := 1 + Real.log ((⌊c*p⌋₊:ℝ)+1)

theorem budget_one (c : ℝ) (p : ℕ) : 1 ≤ budget c p :=
  le_add_of_nonneg_right (Real.log_nonneg (by simp))

theorem budget_pos (c : ℝ) (p : ℕ) : 0 < budget c p :=
  zero_lt_one.trans_le (budget_one ..)

theorem log_le_budget {d p : ℕ} {c : ℝ} (hd : d ≤ ⌊c*p⌋₊+1) (hd' : 0 < d) :
    Real.log d ≤ budget c p := by
  have h := Real.log_le_log (by positivity : 0 < (d:ℝ))
    (show (d:ℝ) ≤ ((⌊c*p⌋₊+1:ℕ):ℝ) by exact_mod_cast hd)
  push_cast at h
  exact h.trans (le_add_of_nonneg_left zero_le_one)

theorem budget_harmonic (c : ℝ) (p : ℕ) :
    ∑ d ∈ Ioc 0 ⌊c*p⌋₊, (d:ℝ)⁻¹ ≤ budget c p := by
  have h := harmonic_bound (show 1 ≤ ⌊c*p⌋₊+1 by omega)
  rw [sum_Ioc_succ_top (by omega),Nat.cast_succ] at h
  exact le_trans (le_add_of_nonneg_right (by positivity)) h

theorem rows_le {b c : ℝ} {h : ℤ} {p K : ℕ} (hp : 0 < p) (hk : 0 < K)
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

theorem log_bound {b c : ℝ} {h : ℤ} {p K : ℕ}
    (hb : 0 < b) (hc : b < c) (hh : h ≠ 0) (hK : 0 < K) (hp : K^20 ≤ p) :
    ‖bilinear b c h p (smallMu (K^2)) log‖ ≤
      typeIConstant b c h * budget c p ^ 2 / K := by
  apply rows_le ((pow_pos hK _).trans_le hp) hK (typeIConstant_nonneg hb hc h)
  intro d hd hne
  have hd₀ := (mem_Ioc.mp hd).1
  have hd' : d ≤ K^4 := by
    apply le_trans _ (Nat.pow_le_pow_right hK (by decide : 2 ≤ 4))
    exact le_of_not_gt fun h => hne (low_zero _ h)
  have hL : 0 < lower b p d := Nat.succ_pos _
  have hR : lower b p d ≤ lower c p d :=
    Nat.succ_le_succ (Nat.div_le_div_right (Nat.floor_mono
      (mul_le_mul_of_nonneg_right hc.le (Nat.cast_nonneg p))))
  have h₁ := log_weight hL hR (fun m => E (h*phase p (d*m)))
    (fun _ hi _ => typeI hb hc hh hK hp hd₀ hd' hi le_rfl)
  have h₂ := log_le_budget (c:=c) (p:=p) (d:=lower c p d)
    (Nat.succ_le_succ (Nat.div_le_self ..)) (Nat.succ_pos _)
  apply le_trans (mul_le_of_le_one_left (norm_nonneg _) (smallMu_bound ..))
  apply h₁.trans
  exact mul_le_mul_of_nonneg_right h₂
    (div_nonneg (mul_nonneg (typeIConstant_nonneg hb hc h) (by positivity)) (by positivity))

theorem pair_bound {b c : ℝ} {h : ℤ} {p K : ℕ}
    (hb : 0 < b) (hc : b < c) (hh : h ≠ 0) (hK : 0 < K) (hp : K^20 ≤ p) :
    ‖bilinear b c h p (smallPair (K^2)) ζ‖ ≤
      typeIConstant b c h * budget c p ^ 2 / K := by
  apply rows_le ((pow_pos hK _).trans_le hp) hK (typeIConstant_nonneg hb hc h)
  intro d hd hne
  obtain ⟨hd₀,hd₁⟩ := mem_Ioc.mp hd
  have hd' : d ≤ K^4 := by
    rw [show K^4 = (K^2)^2 by ring]
    exact le_of_not_gt fun h => hne (smallPair_zero h)
  have he : ∀ m ∈ Ico (lower b p d) (lower c p d),
      (((ζ : ArithmeticFunction ℝ) m):ℂ)*E (h*phase p (d*m)) =
        E (h*phase p (d*m)) := by
    intro m hm
    have h₁ := (mem_Ico.mp hm).1
    have h₂ : 0 < lower b p d := Nat.succ_pos _
    rw [natCoe_apply,zeta_apply_ne (by omega : m ≠ 0)]
    simp
  rw [sum_congr rfl he]
  exact mul_le_mul ((smallPair_bound ..).trans (log_le_budget (by omega) hd₀))
    (typeI hb hc hh hK hp hd₀ hd' le_rfl le_rfl) (norm_nonneg _) (budget_pos ..).le

end A211384Vaughan
