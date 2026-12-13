import Mathlib.Tactic
import Mathlib.Data.Nat.Choose.Factorization
import Mathlib.Data.Nat.GCD.BigOperators
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Estimates for a block of primes

Legendre's formula applied to (y²)! bounds the sum of reciprocals
of primes between y and y² uniformly, without any analytic input
about the distribution of prime numbers.
-/

noncomputable section
namespace A211384Wide.Sieve
open Finset
set_option maxHeartbeats 2000000

private theorem block_dvd {N : ℕ} {T : Finset ℕ}
    (h : ∀ q ∈ T, Nat.Prime q) :
    (∏ q ∈ T, q^(N/q)) ∣ N.factorial := by
  induction T using Finset.induction_on with
  | empty => simp
  | @insert q T hq ih =>
    rw [prod_insert hq]
    have hh := h q (mem_insert_self ..)
    have ht : ∀ r ∈ T, Nat.Prime r := fun r hr => h r (mem_insert_of_mem hr)
    have hco : (q^(N/q)).Coprime (∏ r ∈ T, r^(N/r)) := by
      refine Nat.coprime_prod_right_iff.mpr (fun r hr => Nat.Coprime.pow _ _ ?_)
      exact (Nat.coprime_primes hh (ht _ hr)).mpr (fun h => hq (h ▸ hr))
    refine hco.mul_dvd_of_dvd_of_dvd ?_ (ih ht)
    rw [hh.pow_dvd_iff_le_factorization N.factorial_ne_zero,
      Nat.factorization_factorial hh (show Nat.log q N<Nat.log q N+2 by omega)]
    simpa using (single_le_sum (f:=fun i => N/q^i) (fun _ _ => Nat.zero_le _)
      (show 1 ∈ Ico 1 (Nat.log q N+2) from mem_Ico.mpr ⟨le_rfl,by omega⟩))

private theorem half_div {N q : ℕ} (hq : 0<q) (hle : q≤N) :
    ((N:ℝ)/q) ≤ 2*(↑(N/q:ℕ):ℝ) := by
  rw [div_le_iff₀ (by positivity)]
  have h₀ : q≤N/q*q := Nat.le_mul_of_pos_left _ (Nat.div_pos hle hq)
  have h₁ : N<N/q*q+q := Nat.lt_div_mul_add hq
  exact_mod_cast (show N≤2*(N/q)*q by rw [mul_assoc]; omega)

theorem reciprocal_sum {y : ℕ} {T : Finset ℕ} (hy : 2≤y)
    (ht : ∀ q ∈ T, Nat.Prime q ∧ y<q ∧ q≤y^2) :
    (∑ q ∈ T, 1/(q:ℝ)) ≤ 4 := by
  let N := y^2
  have hp : 0<N := by unfold N; positivity
  have hl := Real.log_pos (show 1<(y:ℝ) by exact_mod_cast hy)
  have h₁ := (Nat.le_of_dvd N.factorial_pos
    (block_dvd (N:=N) (fun q hq => (ht q hq).1))).trans (Nat.factorial_le_pow N)
  have h₂ (q : ℕ) (hq : q∈T) : 0<q^(N/q) := pow_pos (ht q hq).1.pos _
  have h₃ : 0<∏ q∈T,q^(N/q) := prod_pos h₂
  have h₄ := Real.log_le_log (by exact_mod_cast h₃ : (0:ℝ)<↑(∏ q∈T,q^(N/q) : ℕ))
    (by exact_mod_cast h₁ : ↑(∏ q∈T,q^(N/q) : ℕ)≤(N:ℝ)^N)
  rw [Nat.cast_prod,Real.log_prod (fun q hq => by exact_mod_cast (h₂ q hq).ne'),
    Real.log_pow] at h₄
  simp only [Nat.cast_pow,Real.log_pow] at h₄
  have h₅ : Real.log N=2*Real.log y := by
    rw [show N=y^2 from rfl,Nat.cast_pow,Real.log_pow]
    norm_num
  rw [h₅] at h₄
  apply le_of_mul_le_mul_right _ (show 0<(N:ℝ)*Real.log y by positivity)
  rw [sum_mul]
  refine le_trans ?_ (show 2*(∑ q ∈ T, (↑(N/q:ℕ):ℝ)*Real.log q) ≤
    4*((N:ℝ)*Real.log y) by linarith only [h₄])
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro q hq
  obtain ⟨hp₀,hq₁,hq₂⟩ := ht q hq
  rw [←mul_assoc,one_div,inv_mul_eq_div,←mul_assoc]
  exact mul_le_mul (half_div hp₀.pos hq₂) (Real.log_le_log (by positivity)
    (by exact_mod_cast hq₁.le)) hl.le (by positivity)

def density (T : Finset ℕ) : ℝ := ∏ q ∈ T, (1-1/(q:ℝ))
def inflation (T : Finset ℕ) : ℝ := ∏ q ∈ T, (1+2/(q:ℝ))

theorem density_nonneg {T : Finset ℕ} (ht : ∀ q ∈ T, Nat.Prime q) :
    0≤density T := by
  refine Finset.prod_nonneg (fun q hq => sub_nonneg.mpr (div_le_one_of_le₀ ?_ (by positivity)))
  exact_mod_cast (ht q hq).one_lt.le

theorem density_le_one (T : Finset ℕ) (ht : ∀ q ∈ T, Nat.Prime q) : density T≤1 := by
  refine Finset.prod_le_one₀ (fun q hq => sub_nonneg.mpr
    (div_le_one_of_le₀ (by exact_mod_cast (ht q hq).one_lt.le) (by positivity)))
    (fun _ _ => sub_le_self _ (by positivity))

theorem inflation_ge_one (T : Finset ℕ) : 1≤ inflation T :=
  Finset.one_le_prod₀ (fun _ _ => le_add_of_nonneg_right (by positivity))

theorem inflation_bound {T : Finset ℕ} (ht : (∑ q ∈ T, 1/(q:ℝ)) ≤ 4) :
    inflation T≤8192 := by
  have h : (∑ q ∈ T, 2/(q:ℝ)) ≤ 8 := by
    have h₀ := mul_le_mul_of_nonneg_left ht (show (0:ℝ)≤2 by norm_num)
    simpa only [Finset.mul_sum,←mul_div_assoc,mul_one,show (2:ℝ)*4=8 by norm_num] using h₀
  calc
    inflation T ≤ ∏ q ∈ T, Real.exp (2/(q:ℝ)) := by
      refine Finset.prod_le_prod₀ (fun _ _ => by positivity) ?_
      intro q _
      rw [add_comm]
      exact Real.add_one_le_exp _
    _ = Real.exp (∑ q ∈ T, 2/(q:ℝ)) := (Real.exp_sum ..).symm
    _ ≤ Real.exp 8 := Real.exp_le_exp.mpr h
    _ = Real.exp 1 ^ 8 := by rw [←Real.exp_nat_mul]; norm_num
    _ ≤ (3:ℝ)^8 := pow_le_pow_left₀ (Real.exp_pos _).le Real.exp_one_lt_three.le _
    _ ≤ _ := by norm_num

theorem density_inflation {T : Finset ℕ} (ht : ∀ q ∈ T, Nat.Prime q) :
    1≤density T*inflation T := by
  unfold density inflation
  rw [←prod_mul_distrib]
  apply Finset.one_le_prod₀
  intro q hq
  have h : (2:ℝ)≤q := by exact_mod_cast (ht q hq).two_le
  field_simp
  nlinarith

#print axioms reciprocal_sum
#print axioms inflation_bound
end A211384Wide.Sieve
