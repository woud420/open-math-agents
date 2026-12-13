import A211384Bilinear

/-!
# Logarithmic weights and the geometry of a Type I sum

On [L,R) write each term as a difference of consecutive tails.
Partial summation incurs at most a factor log R for the log weight.
-/

noncomputable section
namespace A211384Vaughan

open Finset Filter Topology ArithmeticFunction A211384Box

theorem harmonic_bound {n : ℕ} (hn : 1 ≤ n) :
    ∑ d ∈ Ioc 0 n, (d : ℝ)⁻¹ ≤ 1 + Real.log n := by
  induction n, hn using Nat.le_induction with
  | base => norm_num
  | succ n hn ih =>
    have h : (0:ℝ) < n := by exact_mod_cast hn
    have hl := Real.one_sub_inv_le_log_of_pos (show 0 < ((n:ℝ)+1)/n by positivity)
    rw [Real.log_div (by positivity) h.ne',inv_div] at hl
    have he : 1 - (n:ℝ)/(n+1) = ((n:ℝ)+1)⁻¹ := by field_simp; ring
    rw [he] at hl
    rw [sum_Ioc_succ_top (Nat.zero_le _),Nat.cast_succ]
    linarith only [ih,hl]

theorem log_weight {L R : ℕ} {B : ℝ} (hL : 0 < L) (hl : L ≤ R)
    (f : ℕ → ℂ) (h : ∀ i : ℕ, L ≤ i → i ≤ R → ‖∑ m ∈ Ico i R, f m‖ ≤ B) :
    ‖∑ m ∈ Ico L R, (Real.log m : ℂ)*f m‖ ≤ Real.log R * B := by
  let t := fun i => ∑ m ∈ Ico i R, f m
  let l := fun i : ℕ => Real.log i
  have ht {i : ℕ} (hi : i < R) : t i = f i + t (i+1) := by
    have he : Ico i R = insert i (Ico (i+1) R) := by
      ext m
      simp only [mem_Ico,mem_insert]
      omega
    unfold t
    rw [he,sum_insert (by simp)]
  have hR : t R = 0 := by simp [t]
  have he : (∑ m ∈ Ico L R, (Real.log m : ℂ)*f m) =
      (l L:ℂ)*t L + ∑ m ∈ Ico L R, ((l (m+1) - l m:ℝ):ℂ)*t (m+1) := by
    have hi := sum_Ico_sub (fun i => -((l i:ℂ)*t i)) hl
    rw [hR,mul_zero,neg_zero,zero_sub,neg_neg] at hi
    rw [← hi,← sum_add_distrib]
    apply sum_congr rfl
    intro i hm
    rw [ht (mem_Ico.mp hm).2,Complex.ofReal_sub]
    change (l i:ℂ)*f i = _
    ring
  have hb : 0 ≤ B := (norm_nonneg _).trans (h L le_rfl hl)
  have h₀ : 0 ≤ l L := Real.log_nonneg (by exact_mod_cast hL)
  rw [he]
  apply (norm_add_le ..).trans
  have h₁ : ‖(l L:ℂ)*t L‖ ≤ l L * B := by
    rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg h₀]
    exact mul_le_mul_of_nonneg_left (h L le_rfl hl) h₀
  have h₂ : ‖∑ m ∈ Ico L R, ((l (m+1) - l m:ℝ):ℂ)*t (m+1)‖ ≤
      ∑ m ∈ Ico L R, (l (m+1) - l m)*B := by
    apply (norm_sum_le ..).trans
    apply sum_le_sum
    intro i hi
    obtain ⟨hi₁,hi₂⟩ := mem_Ico.mp hi
    have hm : 0 ≤ l (i+1) - l i := sub_nonneg.mpr
      (Real.log_le_log (by exact_mod_cast (show 0 < i by omega)) (by simp))
    rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg hm]
    exact mul_le_mul_of_nonneg_left (h _ (by omega) (by omega)) hm
  rw [← sum_mul, sum_Ico_sub l hl] at h₂
  change _ ≤ l R * B
  linarith only [h₁,h₂]

def lower (b : ℝ) (p d : ℕ) := ⌊b*p⌋₊ / d + 1

theorem rows {b c : ℝ} {p d : ℕ} (hd : 0 < d) :
    ((Ioc 0 ⌊c*p⌋₊).filter fun m => d*m ∈ band b c p) =
      Ico (lower b p d) (lower c p d) := by
  apply Finset.ext
  intro m
  rw [mem_filter,mem_Ioc,band_mem,mem_Ico,lower,lower,Nat.succ_le_iff,Nat.lt_succ_iff,
    Nat.div_lt_iff_lt_mul hd,Nat.le_div_iff_mul_le hd,mul_comm m d]
  exact ⟨fun h => h.2,fun h => ⟨⟨Nat.pos_of_mul_pos_left ((Nat.zero_le _).trans_lt h.1),
    (Nat.le_mul_of_pos_left _ hd).trans h.2⟩,h⟩⟩

theorem row_sum (b c : ℝ) (h : ℤ) (p : ℕ) (f g : ArithmeticFunction ℝ) :
    bilinear b c h p f g =
      ∑ d ∈ Ioc 0 ⌊c*p⌋₊, ((f d / p : ℝ) : ℂ) *
        ∑ m ∈ Ico (lower b p d) (lower c p d), (g m:ℂ)*E (h*phase p (d*m)) := by
  unfold bilinear region
  rw [sum_filter, sum_product]
  refine sum_congr rfl fun d hd => ?_
  rw [← rows (mem_Ioc.mp hd).1, sum_filter, mul_sum]
  apply sum_congr rfl
  intro m hm
  simp only
  split
  · push_cast
    ring
  simp

end A211384Vaughan
