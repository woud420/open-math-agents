import A211384BoxExcluded

/-!
# Finite reciprocal-phase estimates on integer intervals

The bound keeps the full freedom to choose the block size J and the
tolerance d. Only the ambient interval [M,U] enters the error terms,
so the same estimate applies to every subinterval.
-/

noncomputable section
namespace A211384Box
open Finset
open scoped ComplexConjugate

private theorem partition (f : ℕ → ℂ) (L J n : ℕ) :
    ∑ j ∈ range (J*n), f (L+j) =
      ∑ i ∈ range n, ∑ j ∈ range J, f (L+J*i+j) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.mul_succ, sum_range_add, ih, sum_range_succ]
    simp [Nat.add_assoc]

private theorem trivial_block (θ m : ℝ) (J : ℕ) :
    ‖∑ j ∈ range J, E (θ/(m+j))‖ ≤ J := by
  exact (norm_sum_le ..).trans (by simp)

private theorem blocks {L J n : ℕ} {θ M U d : ℝ}
    (hJ : 0 < J) (hθ : 0 < θ) (hM : 0 < M) (hU : 0 < U) (hd : 0 < d)
    (hL : M ≤ L) (hR : ((L+J*n:ℕ):ℝ) ≤ U) :
    ‖∑ i ∈ range n, ∑ j ∈ range J, E (θ/((L:ℝ)+J*i+j))‖ ≤
      (U/J) * (2/d + 2 * Real.pi * θ * J^3/M^3) +
        (θ/M^2+2) * (d*U^3/(θ*J)+1) * J := by
  let g (i : ℕ) := (L:ℝ)+J*i
  let bad (i : ℕ) := ‖E (θ/(g i)^2) - 1‖ < d
  let B : ℝ := 2/d + 2 * Real.pi * θ * J^3/M^3
  have hB : 0 ≤ B := by unfold B; positivity
  have hj : (0 : ℝ) < J := by exact_mod_cast hJ
  have hlo (i : ℕ) : M ≤ g i := hL.trans (le_add_of_nonneg_right (by positivity))
  have hhi (i : ℕ) (hi : i ∈ range n) : g i ≤ U := by
    unfold g
    push_cast at hR
    apply le_trans _ hR
    gcongr
    exact (mem_range.mp hi).le
  have hn : (n:ℝ) ≤ U/J := by
    rw [le_div_iff₀ hj, mul_comm]
    push_cast at hR
    linarith [Nat.cast_nonneg (α:=ℝ) L]
  classical
  have he : (#{i ∈ range n | bad i} : ℝ) ≤ (θ/M^2+2) * (d*U^3/(θ*J)+1) := by
    apply excluded (L:=(L:ℝ)) hM hU hθ hd hj
    · exact fun i _ => hlo i
    · exact fun i hi => hhi i (mem_filter.mp hi).1
    · exact fun i hi => (mem_filter.mp hi).2
  apply (norm_sum_le ..).trans
  rw [← sum_filter_add_sum_filter_not (range n) bad, add_comm]
  apply add_le_add
  · apply le_trans (b:=∑ _i ∈ (range n).filter (fun i => ¬bad i), B)
    · apply sum_le_sum
      intro i hi
      have h := block hM (hlo i) hd (le_of_not_gt (mem_filter.mp hi).2) J
      rwa [abs_of_pos hθ] at h
    · rw [sum_const,nsmul_eq_mul]
      apply mul_le_mul_of_nonneg_right _ hB
      apply le_trans _ hn
      exact_mod_cast (card_filter_le (range n) (fun i => ¬bad i)).trans (card_range n).le
  · apply le_trans (b:=∑ _i ∈ (range n).filter bad, (J:ℝ))
    · exact sum_le_sum (fun i _ => trivial_block θ (g i) J)
    · rw [sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right he hj.le

private theorem interval_pos {L R J : ℕ} {θ M U d : ℝ}
    (hJ : 0 < J) (hθ : 0 < θ) (hM : 0 < M) (hU : 0 < U) (hd : 0 < d)
    (hL : M ≤ L) (hR : (R:ℝ) ≤ U) (hlr : L ≤ R) :
    ‖∑ m ∈ Ico L R, E (θ/m)‖ ≤
      (U/J) * (2/d + 2 * Real.pi * θ * J^3/M^3) +
        (θ/M^2+2) * (d*U^3/(θ*J)+1) * J + J := by
  let n := (R-L)/J
  let r := (R-L)%J
  have hn : J*n+r = R-L := Nat.div_add_mod ..
  have hR' : ((L+J*n:ℕ):ℝ) ≤ U :=
    (show ((L+J*n:ℕ):ℝ) ≤ R by exact_mod_cast (show L+J*n ≤ R by omega)).trans hR
  rw [sum_Ico_eq_sum_range, ← hn, sum_range_add, partition (fun m : ℕ => E (θ/m)) L J n]
  apply (norm_add_le ..).trans
  apply add_le_add
  · push_cast
    exact blocks hJ hθ hM hU hd hL hR'
  · apply (norm_sum_le ..).trans
    simpa using (show (r:ℝ) ≤ J by exact_mod_cast (Nat.mod_lt (R-L) hJ).le)

theorem interval {L R J : ℕ} {θ M U d : ℝ}
    (hJ : 0 < J) (hθ : θ ≠ 0) (hM : 0 < M) (hU : 0 < U) (hd : 0 < d)
    (hL : M ≤ L) (hR : (R:ℝ) ≤ U) :
    ‖∑ m ∈ Ico L R, E (θ/m)‖ ≤
      (U/J) * (2/d + 2 * Real.pi * |θ| * J^3/M^3) +
        (|θ|/M^2+2) * (d*U^3/(|θ| * J)+1) * J + J := by
  rcases le_total R L with h|h
  · rw [Ico_eq_empty_of_le h, sum_empty, norm_zero]
    positivity
  have h₁ := interval_pos hJ (abs_pos.mpr hθ) hM hU hd hL hR h
  rcases le_total 0 θ with ht|ht
  · rw [abs_of_nonneg ht] at h₁ ⊢
    exact h₁
  · rw [abs_of_nonpos ht] at *
    simpa only [neg_div, ← E_conj, ← map_sum, Complex.norm_conj] using h₁

end A211384Box
