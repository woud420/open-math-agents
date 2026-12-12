import A211384Strong

namespace A211384Uniform
open PrimeSieve

theorem uniform_harmonic {ε : ℝ} (he : 0 < ε) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ F : ℕ → Prop, ∀ [DecidablePred F], Independent F →
      ∀ n : ℕ, PrimeSieve.harmonic (E F n) ≤ ε * PrimeSieve.harmonic (Pr n) + M := by
  obtain ⟨C,hC,h⟩ := A211384Strong.uniform_exp
  let M := 1 + C/ε
  have hM : 1 ≤ M := le_add_of_nonneg_right (by positivity)
  have hc' : C ≤ M*ε := by unfold M; field_simp; linarith
  refine ⟨M,by linarith,?_⟩
  intro F iF hf n
  have hn : 0 ≤ PrimeSieve.harmonic (Pr n) := Finset.sum_nonneg (by intros; positivity)
  apply Real.exp_le_exp.mp
  rw [Real.exp_add,mul_comm]
  have h₁ : M ≤ Real.exp M := by linarith [Real.add_one_le_exp M]
  have h₂ := mul_le_mul h₁ (Real.add_one_le_exp (ε * PrimeSieve.harmonic (Pr n)))
    (by positivity) (Real.exp_pos M).le
  exact (h F hf n).trans (le_trans (by linarith [mul_le_mul_of_nonneg_right hc' hn]) h₂)

end A211384Uniform
