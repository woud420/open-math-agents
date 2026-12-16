import A211384SuperTripleInteriorCounting

/-!
# A simultaneous quotient fall outside a small exceptional set
-/
namespace SuperGrowth.Triple
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 Filter
set_option maxHeartbeats 3500000
set_option maxRecDepth 24000

variable {p q r x y z d N G C l B t : ℕ}

namespace Interior

variable {n m u v w i j k K b c : ℕ}

open Finset Uniform.Grid

variable {s : Finset ℕ}

noncomputable def mean (s : Finset ℕ) (d : ℕ) := ∑ p ∈ s, f (p*d)

theorem progress (hs : ∀ p ∈ s, 0<p) (hd : 1<d) (hc : 2*k<c)
    (h : s.card≤K*(exceptions2 s d).card ∨ c*(a d-a (d-1)) ≤ k*a d) :
    (s.card:ℝ) * (f d - f (d-1)) ≤
      2*K*(mean s d - mean s (d-1)) + s.card*(2*(k:ℝ)/c) := by
  have h₀ := f_mono (show 0<d-1 by omega) (Nat.sub_le d 1)
  have h₁ := count_step hs hd
  change _ ≤ 2*(mean s d - mean s (d-1)) at h₁
  rcases h with h|h
  · have h₂ : (s.card:ℝ) ≤ K*((exceptions2 s d).card:ℝ) := by exact_mod_cast h
    have hz : 0≤ (s.card:ℝ)*(2*(k:ℝ)/c) := by positivity
    linarith only [mul_le_mul_of_nonneg_right h₂ (sub_nonneg.mpr h₀),
      mul_le_mul_of_nonneg_left h₁ (Nat.cast_nonneg (α:=ℝ) K),hz]
  have hd₀ := apos (show 0<d by omega)
  have hd₁ := apos (show 0<d-1 by omega)
  have hx := increasing (show d-1<d by omega)
  have hr : (c:ℝ) * ((a d:ℝ)-a (d-1)) ≤ (k:ℝ)*a d := by
    rw [← Nat.cast_sub hx.le]; exact_mod_cast h
  have h₂ : 0 ≤ 2*(K:ℝ)*(mean s d - mean s (d-1)) := by
    rw [mul_assoc 2, mul_left_comm]
    exact mul_nonneg (by positivity)
      (le_trans (mul_nonneg (by positivity) (sub_nonneg.mpr h₀)) h₁)
  apply le_add_of_nonneg_of_le h₂
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have hy : (0:ℝ)<c := by exact_mod_cast (by omega : 0<c)
  have ht : (0:ℝ)<a (d-1) := by exact_mod_cast hd₁
  have ht' : (0:ℝ)<a d := by exact_mod_cast hd₀
  have hl := Real.log_le_sub_one_of_pos (div_pos ht' ht)
  rw [Real.log_div ht'.ne' ht.ne'] at hl
  unfold f L
  apply hl.trans
  rw [sub_le_iff_le_add,div_le_iff₀ ht,add_mul,one_mul,div_mul_eq_mul_div,
    ←sub_le_iff_le_add,le_div_iff₀ hy]
  have h₃ : (a d:ℝ) ≤ 2*a (d-1) := by
    exact_mod_cast (show a d ≤ 2*a (d-1) from by
      by_contra! hh
      have h₄ := Nat.mul_lt_mul_of_pos_right hc (Nat.sub_pos_of_lt hx)
      have h₅ := Nat.mul_le_mul_left k (show a d ≤ 2*(a d-a (d-1)) by omega)
      nlinarith only [h,h₄,h₅])
  linarith only [hr,mul_le_mul_of_nonneg_left h₃ (Nat.cast_nonneg (α:=ℝ) k)]

end Interior

end SuperGrowth.Triple
#print axioms SuperGrowth.Triple.Interior.progress
