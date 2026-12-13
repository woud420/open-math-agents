import A211384BoxScaled
import A211384BoxPrimeError
import A211384BoxGrowth

/-!
# Growth faster than any power at the short endpoint

On prime-square unit steps, the last interval either has width at
least a(p)² or its width equals a(p) and the associated multiplier H
exceeds every fixed power of p for sufficiently large p.
-/

noncomputable section
namespace A211384Vaughan
open Finset Filter Topology ArithmeticFunction A211384Box
open scoped ArithmeticFunction.zeta
set_option maxHeartbeats 1800000

open OMA.S_oeis_a211384

theorem uniform : Uniform := by
  intro b c hb hc A _ ε hε
  have h₀ : 0 < ε/5 := by positivity
  have hc' := hb.trans hc
  let B := envelopeC b c A
  filter_upwards [k_pos,scale_pos,cutoff b hb,
    budget_k_small hc' h₀ B 2,
    budget_k_small hc' (pow_pos h₀ 2) (2*c*(c+2*B)) 8,
    error_small hb hc h₀] with p hk hK hs hu hv he
  intro h hh hf
  have hk' : (1:ℝ) ≤ k p := by exact_mod_cast hk
  have hf' : |(h:ℝ)| ≤ (A:ℝ)*(k p:ℝ)^4 := by exact_mod_cast hf
  have hkp : (k p:ℝ)^20 ≤ scale p := by exact_mod_cast k_le p
  have hs' : scale p ^ 2 ≤ ⌊b*k p*p⌋₊ :=
    hs.trans (Nat.floor_mono (mul_le_mul_of_nonneg_right
      (le_mul_of_one_le_right hb.le hk') (Nat.cast_nonneg p)))
  have hw := wave_scaled hb hc hk' hf' hh hK (scale_le p) hkp hs' h₀ hu hv
  have hs₁ := he h
  rw [norm_sub_rev] at hs₁
  apply le_trans (mul_le_mul_of_nonneg_left
    (norm_le_norm_sub_add _ (wave (b*k p) (c*k p) h p Λ)) (by positivity))
  rw [mul_add]
  linarith only [hw,hs₁]

theorem large_or_short (D : ℕ) :
    ∀ᶠ p : ℕ in atTop, p.Prime → a (p^2) = a (p^2-1)+1 →
      (a p)^2 ≤ a (p^2)-a (p*(p-1)) ∨
      (a (p^2)-a (p*(p-1)) = a p ∧ (p^D * a p)^2 < a (p^2) ∧
        ∃ H : ℕ, a (p^2) = a p * (a (p-1)*H+1) ∧ p^(2*D) < H) :=
  super_unit uniform D

theorem scale_growth (D : ℕ) :
    ∀ᶠ p : ℕ in atTop, (p^D*a p)^2 < a (p^2) ∨
      p^D*a p < a (p^2) - a (p*(p-1)) :=
  super_scale uniform D

end A211384Vaughan
