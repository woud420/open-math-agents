import A211384Box

/-!
# Real reciprocal phases on a consecutive block

The block estimate compares the reciprocal phase with its tangent at
the left endpoint. All lengths and derivative thresholds are explicit.
-/

noncomputable section
namespace A211384Box

open Finset Complex
open scoped ComplexConjugate

theorem E_sub_norm (x : ℝ) :
    ‖E x - 1‖ = 2 * |Real.sin (Real.pi * x)| := by
  have hx : E x - 1 =
      E (x / 2) * (E (x / 2) - E (-(x / 2))) := by
    rw [mul_sub, ← E_add, ← E_add, add_neg_cancel, E_zero]
    rw [show x/2 + x/2 = x by ring]
  have hhalf : E (x/2) = exp (((Real.pi * x : ℝ) : ℂ)*I) := by
    unfold E
    push_cast
    congr 1
    ring
  have hneg : E (-(x/2)) = exp (-((Real.pi * x : ℝ) : ℂ)*I) := by
    unfold E
    push_cast
    congr 1
    ring
  rw [hx, norm_mul, norm_E, one_mul, hhalf, hneg, exp_mul_I, exp_mul_I, cos_neg, sin_neg]
  rw [show ∀ a b : ℂ, a+b*I-(a + -b*I) = 2*b*I by intros; ring]
  rw [← ofReal_sin, norm_mul, norm_I, mul_one, norm_mul, norm_real, Real.norm_eq_abs]
  norm_num

theorem E_lipschitz (x y : ℝ) :
    ‖E x - E y‖ ≤ 2 * Real.pi * |x-y| := by
  rw [show E x - E y = E y * (E (x-y)-1) by
    rw [mul_sub, ← E_add, add_sub_cancel, mul_one]]
  rw [norm_mul, norm_E, one_mul, E_sub_norm, mul_assoc]
  have := Real.abs_sin_le_abs (x := Real.pi * (x-y))
  rw [abs_mul, abs_of_pos Real.pi_pos] at this
  exact mul_le_mul_of_nonneg_left this (by norm_num)

theorem E_separation (x : ℝ) :
    4 * |x - round x| ≤ ‖E x - 1‖ := by
  have hper : E (x-round x) = E x := by
    have hint : E (round x) = 1 := by
      apply exp_eq_one_iff.mpr
      exact ⟨round x, by simp⟩
    have := E_add (x-round x) (round x)
    rwa [sub_add_cancel, hint, mul_one, eq_comm] at this
  rw [← hper, E_sub_norm]
  have h := Real.le_sin_mul (show 0 ≤ 2 * |x - round x| by positivity)
    (by linarith [abs_sub_round x])
  rw [show Real.pi / 2 * (2 * |x-round x|) = |Real.pi * (x-round x)| by
    rw [abs_mul, abs_of_pos Real.pi_pos]; ring] at h
  have he (t : ℝ) : Real.sin |t| ≤ |Real.sin t| := by
    rcases le_total 0 t with ht | ht
    · rw [abs_of_nonneg ht]
      exact le_abs_self _
    · rw [abs_of_nonpos ht, Real.sin_neg]
      exact neg_le_abs _
  linarith [h.trans (he _)]

theorem geom_bound {x d : ℝ} (hd : 0 < d) (hx : d ≤ ‖E x - 1‖) (J : ℕ) :
    ‖∑ j ∈ range J, E x ^ j‖ ≤ 2/d :=
  (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp (tail_bound hd hx J)

private theorem rem_identity {m : ℝ} (hm : 0 < m) {j : ℝ} (hj : 0 ≤ j) (θ : ℝ) :
    θ/(m+j) - (θ/m + j*(-(θ/m^2))) = θ*j^2/(m^2*(m+j)) := by
  field_simp
  ring

theorem block {m M θ d : ℝ} (hM : 0 < M) (hm : M ≤ m)
    (hd : 0 < d) (hx : d ≤ ‖E (θ/m^2) - 1‖) (J : ℕ) :
    ‖∑ j ∈ range J, E (θ/(m+j))‖ ≤
      2/d + 2 * Real.pi * |θ| * J^3 / M^3 := by
  have hm' := hM.trans_le hm
  let x := -(θ/m^2)
  let L (j : ℕ) := E (θ/m) * E x ^ j
  have hL : ‖∑ j ∈ range J, L j‖ ≤ 2/d := by
    unfold L
    rw [← mul_sum,norm_mul,norm_E,one_mul]
    apply geom_bound hd
    unfold x
    rwa [← E_conj, ← map_one (starRingEnd ℂ), ← map_sub, Complex.norm_conj]
  let B := 2 * Real.pi * (|θ| * J^2 / M^3)
  have hdiff (j : ℕ) (hj : j ∈ range J) : ‖E (θ/(m+j)) - L j‖ ≤ B := by
    have hj' : (j : ℝ) ≤ J := by exact_mod_cast (mem_range.mp hj).le
    unfold L x B
    rw [E_pow, ← E_add]
    apply (E_lipschitz _ _).trans
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    rw [rem_identity hm' (Nat.cast_nonneg j), abs_div, abs_mul, abs_of_nonneg (sq_nonneg (j : ℝ)),
      abs_of_pos (show 0 < m^2*(m+j) by positivity)]
    apply div_le_div₀
    · positivity
    · gcongr
    · positivity
    · rw [pow_succ M 2]
      gcongr
      exact hm.trans (le_add_of_nonneg_right (by positivity))
  calc
    _ ≤ ‖∑ j ∈ range J, L j‖ +
        ‖(∑ j ∈ range J, E (θ/(m+j))) - (∑ j ∈ range J, L j)‖ := by
      simpa using norm_add_le (∑ j ∈ range J, L j)
        ((∑ j ∈ range J, E (θ/(m+j))) - (∑ j ∈ range J, L j))
    _ ≤ 2/d + ∑ _j ∈ range J, B := by
      rw [← sum_sub_distrib]
      exact add_le_add hL ((norm_sum_le ..).trans (sum_le_sum hdiff))
    _ = _ := by simp only [sum_const,card_range,nsmul_eq_mul,B]; ring

end A211384Box
