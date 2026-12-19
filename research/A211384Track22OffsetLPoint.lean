import A211384Track22OffsetLGain

open Nat Finset Real
open scoped BigOperators
namespace OffsetSieve
noncomputable section

variable {M B R : ℕ} {S P : SetP}

theorem total_sub (_h : Good M S) (P : SetP) {U : SetP} (hu : P ⊆ U)
    (hp : ∀ p∈U, p.Prime) (R : ℕ) : total P R S ≤ total U R S := by
  apply Finset.sum_le_sum_of_subset_of_nonneg hu
  intro p hp' _
  split
  · exact le_rfl
  exact row_nonneg R S p (hp p hp')

theorem total_bound (h : Good M S) (R Y : ℕ) {V : SetP} (hv : V ⊆ primesLE Y)
    (c : ℝ) (hc : c≤1)
    (hh : ∀ p∈V, p∉S → row R S p ≤ (1-c)*F R S*cost p) :
    total (primesLE Y) R S ≤ F R S*(mert Y - c*∑ p ∈ V, cost p) := by
  have hh' (p : ℕ) (hp : p∈primesLE Y) :
      (if p ∈ S then 0 else row R S p) ≤
        F R S * (cost p - c*(if p∈V then cost p else 0)) := by
    have hr := (mem_primesLE.mp hp).2
    have hm : 0 ≤ F R S := le_max_left _ _
    have hx := cost_nonneg hr
    by_cases hw : p∈V
    · rw [if_pos hw]
      split
      · exact mul_nonneg hm (by nlinarith)
      refine (hh _ hw (by assumption)).trans (le_of_eq ?_)
      ring
    rw [if_neg hw,mul_zero,sub_zero]
    split
    · exact mul_nonneg hm hx
    exact row_le h hr (by assumption)
  have ht := Finset.sum_le_sum hh'
  rw [←Finset.mul_sum,Finset.sum_sub_distrib,←Finset.mul_sum,←Finset.sum_filter,
    Finset.filter_mem_eq_inter,inter_eq_right.mpr hv] at ht
  exact ht

theorem primes_sub {B i j : ℕ} (hb : 1≤B) (hi : i≤j) :
    primesLE (B^i) ⊆ primesLE (B^j) := by
  intro p hp
  have hh := mem_primesLE.mp hp
  exact mem_primesLE.mpr ⟨hh.1.trans (Nat.pow_le_pow_right hb hi),hh.2⟩

set_option exponentiation.threshold 100001 in
theorem total_large (h : Good M S) (hb : 1≤B) (hl : 10≤Real.log B)
    (hp : P ⊆ primesLE (B^100000)) (hs : 10000*Real.log B ≤ Real.log (number S)) :
    total P (B^99993) S ≤ F (B^99993) S * (99800*Real.log B) := by
  let Y := B^100000
  let Z := B^95000
  have hu : primesLE Z ⊆ primesLE Y := primes_sub hb (by decide)
  have hh := total_sub h P hp (fun _ hp => (mem_primesLE.mp hp).2) (B^99993)
  have h₁ := (mert_bounds (show 0<Y from Nat.pow_pos hb)).2
  have h₂ := (mert_bounds (show 0<Y from Nat.pow_pos hb)).1
  have h₃ := (mert_bounds (show 0<Z from Nat.pow_pos hb)).2
  have he : Real.log Y = 100000 * Real.log B := by
    rw [show (Y:ℝ) = (B:ℝ)^100000 by rw [←Nat.cast_pow],Real.log_pow];norm_num
  have he' : Real.log Z = 95000 * Real.log B := by
    rw [show (Z:ℝ) = (B:ℝ)^95000 by rw [←Nat.cast_pow],Real.log_pow];norm_num
  have h₄ : Real.log (↑(B^99993 : ℕ)) = 99993*Real.log B := by
    rw [Nat.cast_pow,Real.log_pow];norm_num
  rw [he] at h₁ h₂
  rw [he'] at h₃
  refine hh.trans ((total_bound h _ Y (Finset.sdiff_subset (t:=primesLE Z))
    (1/20) (by norm_num) ?_).trans ?_)
  · intro p hp hs'
    obtain ⟨hp,hp'⟩ := mem_sdiff.mp hp
    have hr := (mem_primesLE.mp hp).2
    have hw : Z<p := lt_of_not_ge (fun hx => hp' (mem_primesLE.mpr ⟨hx,hr⟩))
    have hi := Real.log_le_log (by exact_mod_cast Nat.pow_pos (n:=95000) hb : 0<(Z:ℝ))
      (show (Z:ℝ) ≤ p by exact_mod_cast hw.le)
    rw [he'] at hi
    apply row_band h hr hs'
    rw [F,h₄, max_def]
    split <;> linarith
  have ha := Finset.sum_sdiff hu (f:=cost)
  change (∑ p ∈ primesLE Y \ primesLE Z, cost p) + mert Z = mert Y at ha
  exact mul_le_mul_of_nonneg_left (by linarith) (le_max_left _ _)

set_option exponentiation.threshold 100001 in
theorem total_small (h : Good M S) (hb : 1≤B) (hl : 10≤Real.log B)
    (hp : P ⊆ primesLE (B^100000)) (hs : Real.log (number S) ≤ 10000*Real.log B) :
    total P (B^99993) S ≤ F (B^99993) S * (99982*Real.log B) := by
  let Y := B^100000
  let Z := B^50000
  have hu : primesLE Z ⊆ primesLE Y := primes_sub hb (by decide)
  have hh := total_sub h P hp (fun _ hp => (mem_primesLE.mp hp).2) (B^99993)
  have h₁ := (mert_bounds (show 0<Y from Nat.pow_pos hb)).2
  have h₂ := (mert_bounds (show 0<Z from Nat.pow_pos hb)).1
  have he : Real.log Y = 100000 * Real.log B := by
    rw [show (Y:ℝ) = (B:ℝ)^100000 by rw [←Nat.cast_pow],Real.log_pow];norm_num
  have he' : Real.log Z = 50000 * Real.log B := by
    rw [show (Z:ℝ) = (B:ℝ)^50000 by rw [←Nat.cast_pow],Real.log_pow];norm_num
  have h₄ : Real.log (↑(B^99993 : ℕ)) = 99993*Real.log B := by
    rw [Nat.cast_pow,Real.log_pow];norm_num
  rw [he] at h₁
  rw [he'] at h₂
  refine hh.trans ((total_bound h _ Y hu (1/2500) (by norm_num) ?_).trans ?_)
  · intro p hp hs'
    obtain ⟨hx,hr⟩ := mem_primesLE.mp hp
    have hi := Real.log_le_log (by exact_mod_cast hr.pos : 0<(p:ℝ))
      (show (p:ℝ) ≤ Z by exact_mod_cast hx)
    rw [he'] at hi
    apply row_mid h hr hs'
    rw [F,h₄, max_def]
    split <;> linarith
  unfold mert at *
  exact mul_le_mul_of_nonneg_left (by linarith) (le_max_left _ _)

theorem point (h : Good M S) (hb : 1≤B) (hl : 10≤Real.log B)
    (hp : P ⊆ primesLE (B^100000)) :
    total P (B^99993) S + F (B^99993) S ≤
      F (B^99993) S ^ 2 + 999/1000 * F (B^99993) S * Real.log (number S) := by
  let A := F (B^99993) S
  let X := Real.log (number S)
  have h₀ : 0 ≤ A := le_max_left _ _
  have he : A = max 0 (99993*Real.log B-X) := by
    unfold A F X
    rw [Nat.cast_pow,Real.log_pow];norm_num
  have hh : 99993*Real.log B-X ≤ A := he.symm ▸ le_max_right _ _
  change _ + A ≤ A^2 + 999/1000 * A * X
  rcases le_total X (10000*Real.log B) with hs|hs
  · have hm : 99982*Real.log B + 1 ≤ A + 999/1000*X := by linarith
    have hu : total P (B^99993) S ≤ A * (99982*Real.log B) := total_small h hb hl hp hs
    linarith [mul_le_mul_of_nonneg_left hm h₀]
  have hu : total P (B^99993) S ≤ A * (99800*Real.log B) := total_large h hb hl hp hs
  have hm : 99800*Real.log B + 1 ≤ A + 999/1000*X := by linarith
  linarith [mul_le_mul_of_nonneg_left hm h₀]


end
end OffsetSieve
