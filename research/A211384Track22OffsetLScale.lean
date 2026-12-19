import A211384Track22OffsetLErrors

open Nat Finset Real
open scoped BigOperators
namespace OffsetSieve
noncomputable section

variable {M B Y : ℕ} {P : SetP}

theorem card_bound (hp : P ⊆ primesLE Y) : P.card ≤ Y := by
  have hs : P ⊆ Icc 1 Y := by
    intro p hp'
    obtain ⟨hh,hr⟩ := mem_primesLE.mp (hp hp')
    exact mem_Icc.mpr ⟨hr.one_le,hh⟩
  simpa using Finset.card_le_card hs

theorem numeric (b m : ℝ) (hb : 10000000000 ≤ b) (hm : 1≤m) (hm' : m≤b) :
    (b^100000+2) * (b^99993 * (9 * (100000 * Real.log b)^3))^2 <
      (b^100000)^3 / m := by
  have h₁ : 1<b := by linarith
  have h₂ := Real.log_le_sub_one_of_pos (by linarith : 0<b)
  have h₃ := Real.log_nonneg h₁.le
  have hx : 2 ≤ b^100000 := by
    exact le_trans (by linarith : 2≤b) (le_self_pow₀ h₁.le (by decide))
  have hi : 162*(100000:ℝ)^6 < b^7 := by
    have := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 10000000000) hb 7
    norm_num at *
    linarith
  have hl : 0 < b := by linarith
  have hh : 100000 * Real.log b ≤ 100000*b := by linarith
  have ha := pow_le_pow_left₀ (by positivity : 0 ≤ 100000 * Real.log b) hh 3
  have hu := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ha
    (by norm_num : (0:ℝ) ≤ 9)) (pow_nonneg hl.le 99993)
  have hv := pow_le_pow_left₀ (by exact mul_nonneg (pow_nonneg hl.le _) (by positivity) : 0 ≤ b^99993 * (9 * (100000 * Real.log b)^3)) hu 2
  rw [lt_div_iff₀ (by linarith)]
  calc
    _ ≤ (2*b^100000) * (b^99993 * (9 * (100000*b)^3))^2 * b := by
      exact mul_le_mul (mul_le_mul (by linarith) hv (sq_nonneg _) (by linarith))
        hm' (by linarith) (mul_nonneg (by linarith) (sq_nonneg _))
    _ = (162*100000^6)*(b^(299993:ℕ)) := by ring
    _ < b^7 * b^(299993:ℕ) := mul_lt_mul_of_pos_right hi (pow_pos hl _)
    _ = (b^100000)^3 := by ring

set_option exponentiation.threshold 100001 in
theorem Good.sift_numeric (h : Good M P) (hM : 1<M) (hm : M≤B)
    (hb : 10000000000≤B) (hl : 10≤Real.log B) (hp : P ⊆ primesLE (B^100000)) :
    ∃ n ∈ range ((B^100000)^3), 1<n ∧ n ≡ 1 [MOD M] ∧ ∀ p∈P, ¬p∣n := by
  let Y := B^100000
  let R := B^99993
  have hb' : 1≤B := by omega
  have hR : 0<R := Nat.pow_pos hb'
  have hr : R≤Y := Nat.pow_le_pow_right hb' (by decide)
  have he : Real.log Y = 100000 * Real.log B := by
    rw [show (Y:ℝ) = (B:ℝ)^100000 by rw [←Nat.cast_pow],Real.log_pow];norm_num
  have hy : 2 ≤ Real.log Y := by linarith
  let W := (R : ℝ) * (9 * (Real.log Y)^3)
  have hu : (norm P (F R))^2 ≤ W^2 :=
    pow_le_pow_left₀ (h.norm_nonneg _) (h.norm_F hR hr hy) _
  apply h.sift hM (F R) (W^2) hu
  · exact fun p hp => pow_le_pow_left₀ ((h.sub (erase_subset p P)).norm_nonneg _)
      (h.norm_dif hR hr hy hp) _
  have hi := pow_le_pow_left₀ (abs_nonneg _) (h.one_le_norm (F R)) 2
  rw [sq_abs] at hi
  have hh : (P.card:ℝ) ≤ Y := by exact_mod_cast card_bound hp
  have hn : ((Y:ℝ)+2) * W^2 < ((Y^3 : ℕ) : ℝ)/M := by
    unfold W
    rw [he]
    unfold R Y
    simp only [Nat.cast_pow]
    exact numeric _ _ (by exact_mod_cast hb) (by exact_mod_cast hM.le) (by exact_mod_cast hm)
  have hv := h.energy_pos hb' hl hp
  have hc := mul_le_mul_of_nonneg_right hh (sq_nonneg W)
  have hg : 0 ≤ ((Y^3 : ℕ) : ℝ)/M := by positivity
  exact lt_of_lt_of_le (by linarith) (le_mul_of_one_le_right hg hv)


end
end OffsetSieve
