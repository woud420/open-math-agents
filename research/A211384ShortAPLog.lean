import A211384ShortAPProduct

/-!
# A logarithmic bound for the large primes in one arithmetic progression
-/
noncomputable section
namespace A211384Short
open Finset Real
set_option maxHeartbeats 2800000
set_option maxRecDepth 15000

variable {K n b x A : ℕ} {S : Finset ℕ}

theorem ap_log (hK : 0<K) (hx : ∀ i ∈ range n, K*(b+i)+1 ≤ x)
    (hs : ∀ p ∈ S, p.Prime ∧ n<p ∧ ∃ i ∈ range n, K*(b+i)+1=p)
    (hA : K*x ≤ A*n) (hp : 0<A) :
    ∑ p ∈ S, log p ≤ (log A+1)*n := by
  have h₀ := (ap_product hK hx hs).trans (Nat.pow_le_pow_left hA n)
  have h₁ : (∏ p ∈ S, (p:ℝ)) * n.factorial ≤ ((A:ℝ)*n)^n := by
    rw [←Nat.cast_prod,←Nat.cast_mul,←Nat.cast_mul,←Nat.cast_pow]
    exact Nat.cast_le.mpr h₀
  rw [mul_pow] at h₁
  have h₂ : 0 < (n.factorial:ℝ) := by exact_mod_cast Nat.factorial_pos n
  have h₃ : (∏ p ∈ S, (p:ℝ)) ≤ (A:ℝ)^n * exp n := by
    calc
      _ ≤ ((A:ℝ)^n * (n:ℝ)^n) / n.factorial := (le_div_iff₀ h₂).mpr h₁
      _ = (A:ℝ)^n * ((n:ℝ)^n / n.factorial) := by rw [mul_div_assoc]
      _ ≤ _ := mul_le_mul_of_nonneg_left (pow_div_factorial_le_exp _ (by positivity) n)
        (by positivity)
  have h₄ (p : ℕ) (h : p ∈ S) : 0 < (p:ℝ) := by exact_mod_cast (hs p h).1.pos
  have h₅ := log_le_log (prod_pos h₄) h₃
  rw [log_prod (fun p h => (h₄ p h).ne'),log_mul (by positivity) (by positivity),
    log_pow,log_exp] at h₅
  exact h₅.trans_eq (by ring)

end A211384Short
#print axioms A211384Short.ap_log
