import A211384TypeI
import A211384BoxTypeII

/-!
# A second moment bound for a block of the shorter variable

Split the two-index sum of absolute correlations into a diagonal,
and a contribution of size 1/K for each pair of distinct indices.
The block cardinality cancels this denominator.
-/

noncomputable section
namespace A211384Vaughan
open Finset A211384Box
open scoped ComplexConjugate

set_option maxHeartbeats 1600000

def corr (M : Finset ℕ) (F : ℕ → ℕ → ℂ) (d e : ℕ) :=
  ∑ m ∈ M, F d m * conj (F e m)

theorem corr_symm (M : Finset ℕ) (F : ℕ → ℕ → ℂ) (d e : ℕ) :
    ‖corr M F d e‖ = ‖corr M F e d‖ := by
  rw [← Complex.norm_conj (corr M F d e)]
  unfold corr
  simp only [map_sum,map_mul,starRingEnd_self_apply]
  simp [mul_comm]

theorem square_expand (M S : Finset ℕ) (F : ℕ → ℕ → ℂ) :
    ∑ m ∈ M, ‖∑ d ∈ S, F d m‖^2 ≤ ∑ d ∈ S, ∑ e ∈ S, ‖corr M F d e‖ := by
  have he : ((∑ m ∈ M, ‖∑ d ∈ S, F d m‖^2 : ℝ):ℂ) =
      ∑ d ∈ S, ∑ e ∈ S, corr M F d e := by
    simp only [Complex.ofReal_sum,Complex.ofReal_pow,← Complex.mul_conj',map_sum,
      Finset.sum_mul_sum,corr]
    rw [sum_comm]
    exact sum_congr rfl fun d _ => sum_comm
  have h₁ : 0 ≤ ∑ m ∈ M, ‖∑ d ∈ S, F d m‖^2 := sum_nonneg fun _ _ => sq_nonneg _
  rw [← Real.norm_of_nonneg h₁,← Complex.norm_real,he]
  exact (norm_sum_le ..).trans (sum_le_sum fun _ _ => norm_sum_le ..)

theorem gram {M S : Finset ℕ} (F : ℕ → ℕ → ℂ) (w : ℕ → ℝ) {K : ℕ} {B D : ℝ}
    (hK : 0 < K) (hs : S.card ≤ K) (hD : 0 ≤ D)
    (hw : ∀ d ∈ S, 0 ≤ w d)
    (hd : ∀ d ∈ S, ‖corr M F d d‖ ≤ B * w d)
    (hp : ∀ d ∈ S, ∀ e ∈ S, d < e → ‖corr M F d e‖ ≤ (D/K)*(w d + w e)) :
    ∑ m ∈ M, ‖∑ d ∈ S, F d m‖^2 ≤ (B + 2*D) * ∑ d ∈ S, w d := by
  apply (square_expand M S F).trans
  have hrow (d : ℕ) (hd' : d ∈ S) :
      ∑ e ∈ S, ‖corr M F d e‖ ≤ B*w d +
        D/K*((S.card:ℝ)*w d + ∑ e ∈ S, w e) := by
    calc
      _ ≤ ∑ e ∈ S, ((if e=d then B*w d else 0) + D/K*(w d + w e)) := by
        apply sum_le_sum
        intro e he
        rcases lt_trichotomy d e with hl|rfl|hl
        · rw [ite_eq_right hl.ne',zero_add]
          exact hp d hd' e he hl
        · rw [ite_eq_left rfl]
          exact (hd d hd').trans (le_add_of_nonneg_right
            (mul_nonneg (by positivity) (add_nonneg (hw d hd') (hw d hd'))))
        rw [ite_eq_right hl.ne,zero_add,corr_symm,add_comm (w d)]
        exact hp e he d hd' hl
      _ = _ := by
        rw [sum_add_distrib, sum_ite_eq',ite_eq_left hd',← mul_sum,sum_add_distrib,
          sum_const,nsmul_eq_mul]
  apply (sum_le_sum hrow).trans
  rw [sum_add_distrib,← mul_sum,← mul_sum,sum_add_distrib,← mul_sum,sum_const,nsmul_eq_mul]
  have hle : D / K * (S.card:ℝ) ≤ D := by
    rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast hs) hD
  have h := mul_le_mul_of_nonneg_right hle (sum_nonneg hw)
  linarith only [h]

theorem weight_pair {d e : ℕ} (hd : 0 < d) (hde : d < e) (he : e ≤ d+d)
    (u v : ℝ) : |u| * |v|/d ≤ |u|^2/d + |v|^2/e := by
  have hd' : (0:ℝ) < d := by exact_mod_cast hd
  have he' : (0:ℝ) < e := by exact_mod_cast hd.trans hde
  have h : (e:ℝ) ≤ d+d := by exact_mod_cast he
  field_simp
  nlinarith only [mul_nonneg he'.le (sq_nonneg (|u|-|v|)),
    mul_le_mul_of_nonneg_right h (sq_nonneg |v|),mul_nonneg he'.le (sq_nonneg |u|)]

end A211384Vaughan
