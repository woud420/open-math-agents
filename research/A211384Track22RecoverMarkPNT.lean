/-
Copyright (c) 2026 The PrimeNumberTheoremAnd contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jose Francisco Antonio Balderas, Vincent Beffara, Alex Kontorovich, Terence Tao,
  Ruben Van de Velde, Arend Mellendijk, Alastair Irving

Modified for A211384. Selected lemmas from Mathlib v4.36.0,
Mathlib/NumberTheory/LSeries/WeakPNT.lean, backported to Lean and Mathlib 4.33.1.
-/
import A211384Track22RecoverMarkWiener
import A211384Track22RecoverMarkCheb
import Mathlib.NumberTheory.LSeries.PrimesInAP

open Nat hiding log
open ArithmeticFunction.vonMangoldt Filter LSeries Chebyshev Real Finset ZMod Asymptotics
open scoped Topology

/-- **The prime number theorem in arithmetic progressions**, von Mangoldt form, stated for a unit
`a` of `ZMod q`: the average of `residueClass a` over `[0, x]` tends to `(φ q)⁻¹`. -/
theorem ArithmeticFunction.vonMangoldt.tendsto_sum_residueClass_div_atTop {q : ℕ} [NeZero q]
    {a : ZMod q} (ha : IsUnit a) :
    Tendsto (fun x : ℝ ↦ (∑ n ∈ Icc 0 ⌊x⌋₊, residueClass a n) / x) atTop (𝓝 (φ q)⁻¹) :=
  WienerIkehara.tendsto_sum_div (C := log 4 + 4) (G := LFunctionResidueClassAux a)
    (fun N ↦ (sum_le_sum fun i _ ↦ residueClass_le a i).trans (sum_range_vonMangoldt_le N))
    (continuousOn_LFunctionResidueClassAux a)
    (fun s hs ↦ by rw [eqOn_LFunctionResidueClassAux ha hs]; push_cast; ring)
    (residueClass_nonneg a)

/-- **The prime number theorem in arithmetic progressions**, von Mangoldt form.  For `a` coprime
to `q`, the von Mangoldt function summed over `n ≤ x` with `n ≡ a [MOD q]` grows like
`x / φ q`. -/
theorem ArithmeticFunction.vonMangoldt.tendsto_sum_modEq_div_atTop {q a : ℕ} [NeZero q]
    (ha : a.Coprime q) :
    Tendsto (fun x : ℝ ↦ (∑ n ∈ Icc 0 ⌊x⌋₊ with n ≡ a [MOD q], Λ n) / x) atTop (𝓝 (φ q)⁻¹) := by
  apply (tendsto_sum_residueClass_div_atTop ((isUnit_iff_coprime a q).mpr ha)).congr
  simp [residueClass, Set.indicator_apply, sum_filter, natCast_eq_natCast_iff]

namespace Chebyshev

theorem tendsto_sum_log_prime_modEq_div_atTop {q a : ℕ} [NeZero q] (ha : a.Coprime q) :
    Tendsto (fun x : ℝ ↦ (∑ p ∈ Ioc 0 ⌊x⌋₊ with p.Prime ∧ p ≡ a [MOD q], log p) / x) atTop
      (𝓝 (φ q)⁻¹) := by
  have hψ : Tendsto (fun x : ℝ ↦ (∑ n ∈ Ioc 0 ⌊x⌋₊ with n ≡ a [MOD q], Λ n) / x) atTop
      (𝓝 (φ q)⁻¹) :=
    (tendsto_sum_modEq_div_atTop ha).congr fun x ↦ by
      rw [sum_filter, sum_filter, ← add_sum_Ioc_eq_sum_Icc] <;> simp
  simpa using (hψ.sub (isLittleO_sum_vonMangoldt_with_sum_prime_log_with
    (· ≡ a [MOD q])).tendsto_div_nhds_zero).congr <| by grind

end Chebyshev

#print axioms Chebyshev.tendsto_sum_log_prime_modEq_div_atTop
