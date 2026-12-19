import A211384Track22OffsetLCriterion
import A211384Track22OffsetLMertens

open Nat Finset Real
open scoped BigOperators
namespace OffsetSieve
noncomputable section



def F (R : ℕ) (S : SetP) : ℝ := max 0 (Real.log R - Real.log (number S))

def row (R : ℕ) (S : SetP) (p : ℕ) :=
  (dif (F R) p S)^2 / p + 999/1000 * F R (insert p S) * cost p

theorem row_gain {R p M : ℕ} {S : SetP}
    (h : Good M S) (hp : p.Prime) (hs : p ∉ S) :
    row R S p ≤ (F R S - F R (insert p S)/1000)*cost p ∧
    row R S p ≤ ((dif (F R) p S)^2/(p-1:ℝ) + 999/1000 * F R (insert p S) * cost p) := by
  have hp' : 1 < (p:ℝ) := by exact_mod_cast hp.one_lt
  have hv : 0 < (p:ℝ)-1 := by linarith
  have hn : Real.log (number (insert p S)) = Real.log p + Real.log (number S) := by
    rw [show number (insert p S) = p * number S by simp [number, hs],
      Nat.cast_mul,Real.log_mul]
    · exact_mod_cast hp.ne_zero
    exact_mod_cast h.pos.ne'
  have hu : 0 ≤ Real.log p := Real.log_nonneg hp'.le
  have h₁ : 0 ≤ dif (F R) p S ∧ dif (F R) p S ≤ Real.log p := by
    unfold dif F
    rw [hn]
    constructor <;> simp only [max_def] <;> split_ifs <;> linarith
  have h₂ : row R S p ≤ ((dif (F R) p S)^2/(p-1:ℝ) +
      999/1000 * F R (insert p S) * cost p) :=
    add_le_add_left (div_le_div_of_nonneg_left (sq_nonneg _) hv (by linarith)) _
  refine ⟨h₂.trans ?_,h₂⟩
  have he := mul_le_mul_of_nonneg_left h₁.2 h₁.1
  unfold cost
  field_simp
  unfold dif at *
  linarith

theorem row_band {R p M : ℕ} {S : SetP}
    (h : Good M S) (hp : p.Prime) (hs : p ∉ S)
    (ha : 20*F R S ≤ 19 * Real.log p) :
    row R S p ≤ (1-1/20)*F R S*cost p := by
  have h₁ : 0 ≤ F R S := le_max_left _ _
  have h₂ : Real.log R - Real.log (number S) ≤ F R S := le_max_right _ _
  have hv : F R (insert p S) = 0 := by
    rw [F,show number (insert p S) = p * number S by simp [number, hs],
      Nat.cast_mul,Real.log_mul (by exact_mod_cast hp.ne_zero) (by exact_mod_cast h.pos.ne')]
    exact max_eq_left (by linarith)
  apply (row_gain (R:=R) h hp hs).2.trans
  rw [dif,hv,sub_zero,mul_zero,zero_mul,add_zero,cost,←mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (by linarith [show 1<(p:ℝ) by exact_mod_cast hp.one_lt])
  nlinarith [mul_le_mul_of_nonneg_left ha h₁]

theorem row_mid {R p M : ℕ} {S : SetP}
    (h : Good M S) (hp : p.Prime) (hs : p ∉ S)
    (ha : 5*Real.log p ≤ 3*F R S) :
    row R S p ≤ (1-1/2500)*F R S*cost p := by
  apply (row_gain (R:=R) h hp hs).1.trans
  apply mul_le_mul_of_nonneg_right _ (cost_nonneg hp)
  have hn : Real.log (number (insert p S)) = Real.log p + Real.log (number S) := by
    rw [show number (insert p S) = p * number S by simp [number, hs],
      Nat.cast_mul,Real.log_mul (by exact_mod_cast hp.ne_zero) (by exact_mod_cast h.pos.ne')]
  unfold F at *
  rw [hn]
  simp only [max_def] at *
  split_ifs at * <;> linarith [Real.log_nonneg
    (show 1≤(p:ℝ) by exact_mod_cast hp.one_le)]

theorem row_nonneg (R : ℕ) (S : SetP) (p : ℕ) (hp : p.Prime) :
    0 ≤ row R S p := by
  have : 0 ≤ F R (insert p S) := le_max_left _ _
  have := cost_nonneg hp
  unfold row
  positivity

theorem row_le {R p M : ℕ} {S : SetP} (h : Good M S) (hp : p.Prime) (hs : p ∉ S) :
    row R S p ≤ F R S*cost p := by
  have := (row_gain (R:=R) h hp hs).1
  exact this.trans (mul_le_mul_of_nonneg_right
    (sub_le_self _ (div_nonneg (le_max_left _ _) (by norm_num))) (cost_nonneg hp))

def total (P : SetP) (R : ℕ) (S : SetP) :=
  ∑ p ∈ P, if p ∈ S then 0 else row R S p


end
end OffsetSieve
