import A211384BoxCut

/-!
# Harmonic Cauchy–Schwarz for the long bilinear term

At a fixed m, only 1+⌊N/(mK)⌋ blocks can occur. On the support of
the long factors N/(mK) is at least one. The resulting estimate gives
the reciprocal weight 1/m in the first Cauchy–Schwarz factor.
-/

noncomputable section
namespace A211384Vaughan
open Finset

private def active (K N j m : ℕ) : Prop := j ≤ N/m/K ∧ m ≤ N/(K^2+1)

private instance (K N j m : ℕ) : Decidable (active K N j m) := by
  unfold active
  infer_instance

private theorem count_active {K N m : ℕ} {B : ℝ}
    (hK : 0 < K) (hN : (N:ℝ) ≤ B) (hm : 0 < m) :
    (#{j ∈ range (N+1) | active K N j m} : ℝ) ≤ 2 * (B/K) / m := by
  by_cases hs : m ≤ N/(K^2+1)
  · have hc : #{j ∈ range (N+1) | active K N j m} ≤ N/m/K + 1 := by
      apply le_trans _ (card_range (N/m/K+1)).le
      apply card_le_card
      exact fun j hj => mem_range.mpr (Nat.lt_succ_of_le (mem_filter.mp hj).2.1)
    have hmk : m*K ≤ N := by
      apply le_trans _ ((Nat.le_div_iff_mul_le (by positivity)).mp hs)
      exact Nat.mul_le_mul_left m (by nlinarith)
    have h1 : 1 ≤ N/m/K := by
      rw [Nat.div_div_eq_div_mul]
      exact Nat.div_pos hmk (Nat.mul_pos hm hK)
    have hc' : (#{j ∈ range (N+1) | active K N j m} : ℝ) ≤ 2 * ((N/m/K:ℕ):ℝ) := by
      exact_mod_cast (show #{j ∈ range (N+1) | active K N j m} ≤ 2 * (N/m/K) by omega)
    apply hc'.trans
    rw [Nat.div_div_eq_div_mul]
    apply le_trans (mul_le_mul_of_nonneg_left (Nat.cast_div_le (α:=ℝ)) (by norm_num : (0:ℝ) ≤ 2))
    rw [Nat.cast_mul, mul_comm (m:ℝ), ← mul_div_assoc, ← div_div]
    gcongr
    exact le_trans (le_of_eq (by rw [mul_div_assoc])) (by gcongr)
  · have he : {j ∈ range (N+1) | active K N j m} = ∅ := by
      ext j
      simp [active, hs]
    have hB := (Nat.cast_nonneg N).trans hN
    rw [he,card_empty,Nat.cast_zero]
    positivity

private theorem sum_active {K N : ℕ} {B : ℝ} (hK : 0 < K) (hN : (N:ℝ) ≤ B)
    (f : ℕ → ℝ) :
    ∑ j ∈ range (N+1), ∑ m ∈ Ioc 0 N, (if active K N j m then |f m| else 0)^2 ≤
      2*(B/K)*(∑ m ∈ Ioc 0 N, |f m|^2 / m) := by
  rw [sum_comm, mul_sum]
  apply sum_le_sum
  intro m hm
  simp only [ite_pow, zero_pow (by decide : 2 ≠ 0), ← sum_filter, sum_const, nsmul_eq_mul]
  apply (mul_le_mul_of_nonneg_right (count_active hK hN (mem_Ioc.mp hm).1)
    (sq_nonneg |f m|)).trans
  exact le_of_eq (by ring)

private theorem sum_block_bound {K N : ℕ} {D : ℝ}
    (g : ℕ → ℝ) (X : ℕ → ℕ → ℂ)
    (hblock : ∀ j ∈ range (N+1), ∑ m ∈ Ioc 0 N, ‖X j m‖^2 ≤
      D * ∑ d ∈ (Ioc 0 N).filter (fun d => d/K=j), |g d|^2 / d) :
    ∑ j ∈ range (N+1), ∑ m ∈ Ioc 0 N, ‖X j m‖^2 ≤
      D * ∑ d ∈ Ioc 0 N, |g d|^2/d := by
  apply (sum_le_sum hblock).trans
  have hmap (d : ℕ) (hd : d ∈ Ioc 0 N) : d/K ∈ range (N+1) :=
    mem_range.mpr (Nat.lt_succ_of_le ((Nat.div_le_self ..).trans (mem_Ioc.mp hd).2))
  rw [← mul_sum, sum_fiberwise_of_maps_to (g:=fun d => d/K) hmap]

theorem cauchy_blocks {K N : ℕ} {B D : ℝ} (hK : 0 < K) (hN : (N:ℝ) ≤ B)
    (f g : ℕ → ℝ) (X : ℕ → ℕ → ℂ)
    (hblock : ∀ j ∈ range (N+1), ∑ m ∈ Ioc 0 N, ‖X j m‖^2 ≤
      D * ∑ d ∈ (Ioc 0 N).filter (fun d => d/K=j), |g d|^2 / d)
    (hzero : ∀ j m : ℕ, N/m/K < j ∨ N/(K^2+1) < m → X j m = 0) :
    ‖∑ j ∈ range (N+1), ∑ m ∈ Ioc 0 N, (f m:ℂ)*X j m‖^2 ≤
      2*(B/K)*(∑ m ∈ Ioc 0 N, |f m|^2/m) * (D * ∑ d ∈ Ioc 0 N, |g d|^2/d) := by
  let s := (range (N+1)) ×ˢ Ioc 0 N
  let F (a : ℕ × ℕ) := if active K N a.1 a.2 then |f a.2| else 0
  let G (a : ℕ × ℕ) := ‖X a.1 a.2‖
  have hsum : ‖∑ j ∈ range (N+1), ∑ m ∈ Ioc 0 N, (f m:ℂ)*X j m‖ ≤
      ∑ a ∈ s, F a * G a := by
    rw [← sum_product' _ _ (fun j m => (f m:ℂ)*X j m)]
    apply (norm_sum_le ..).trans
    apply sum_le_sum
    rintro ⟨j,m⟩ _
    simp only [F,G,norm_mul,Complex.norm_real,Real.norm_eq_abs]
    split
    · exact le_rfl
    · rename_i h
      unfold active at h
      have hx := hzero j m (by omega)
      simp [hx]
  apply (pow_le_pow_left₀ (norm_nonneg _) hsum 2).trans
  apply (sum_mul_sq_le_sq_mul_sq s F G).trans
  have hB := (Nat.cast_nonneg N).trans hN
  apply mul_le_mul _ _ (by positivity) (by positivity)
  · rw [sum_product]
    exact sum_active hK hN f
  · rw [sum_product]
    exact sum_block_bound g X hblock

end A211384Vaughan
