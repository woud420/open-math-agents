import A211384BoxUniform

/-!
# Uniform estimate for the inner Type I sum

The scale is M=bp/d. The phase derivative at this scale has absolute
value |h|d/b², uniformly for left factors d at most K⁴.
-/

noncomputable section
namespace A211384Box
open Finset

def typeID (b c : ℝ) (h : ℤ) := b^2 + (c+1)/b + |(h:ℝ)|/b^2

def typeIConstant (b c : ℝ) (h : ℤ) : ℝ := reciprocalConstant (typeID b c h) * b

theorem typeID_bounds {b c : ℝ} (hb : 0 < b) (hc : b < c) (h : ℤ) :
    0 < typeID b c h ∧ b^2 ≤ typeID b c h ∧
      c+1 ≤ typeID b c h * b ∧ |(h:ℝ)|/b^2 ≤ typeID b c h := by
  have hc' := hb.trans hc
  have h₁ := sq_pos_of_pos hb
  have h₂ : 0 < (c+1)/b := by positivity
  have h₃ : 0 ≤ |(h:ℝ)|/b^2 := by positivity
  unfold typeID
  refine ⟨by linarith, by linarith, (div_le_iff₀ hb).mp ?_, by linarith⟩
  linarith

theorem typeIConstant_nonneg {b c : ℝ} (hb : 0 < b) (hc : b < c) (h : ℤ) :
    0 ≤ typeIConstant b c h :=
  (mul_pos (reciprocalConstant_pos (typeID_bounds hb hc h).1) hb).le

theorem lower_end {b : ℝ} {p d L : ℕ} (hb : 0 < b) (hd : 0 < d)
    (hL : ⌊b*p⌋₊/d + 1 ≤ L) : b*p/d ≤ (L:ℝ) := by
  have h₁ := (Nat.div_lt_iff_lt_mul hd).mp (show ⌊b*p⌋₊/d < L by omega)
  have h₂ := (Nat.floor_lt (by positivity : 0 ≤ b*p)).mp h₁
  exact (div_le_iff₀ (by positivity : (0:ℝ)<d)).mpr (by exact_mod_cast h₂.le)

theorem upper_end {c : ℝ} {p d R : ℕ} (hc : 0 < c) (hd : 0 < d)
    (hdp : d ≤ p) (hR : R ≤ ⌊c*p⌋₊/d + 1) : (R:ℝ) ≤ (c+1)*p/d := by
  have h₁ : R*d ≤ ⌊c*p⌋₊+p := by
    apply (Nat.mul_le_mul_right d hR).trans
    rw [Nat.add_mul,one_mul]
    exact Nat.add_le_add (Nat.div_mul_le_self ..) hdp
  have h₂ : (R:ℝ)*d ≤ (⌊c*p⌋₊:ℝ)+p := by exact_mod_cast h₁
  rw [le_div_iff₀ (by positivity : (0:ℝ)<d)]
  linarith [Nat.floor_le (by positivity : 0 ≤ c*p)]

theorem phase_mul (h : ℤ) (p d m : ℕ) :
    (h:ℝ) * phase p (d*m) = (h * (p:ℝ)^2 / d) / m := by
  rw [phase, Nat.cast_mul, div_div, mul_div_assoc]

theorem typeI {b c : ℝ} {h : ℤ} {p d K L R : ℕ}
    (hb : 0 < b) (hc : b < c) (hh : h ≠ 0) (hK : 0 < K) (hp : K^20 ≤ p)
    (hd : 0 < d) (hd' : d ≤ K^4) (hL : ⌊b*p⌋₊/d + 1 ≤ L) (hR : R ≤ ⌊c*p⌋₊/d + 1) :
    ‖∑ m ∈ Ico L R, E (h * phase p (d*m))‖ ≤ typeIConstant b c h * p / ((d:ℝ)*K) := by
  have hp₀ : 0 < p := (pow_pos hK 20).trans_le hp
  have hp' : (0:ℝ) < p := by positivity
  have hd₀ : (0:ℝ) < d := by positivity
  have hd₁ : (1:ℝ) ≤ d := by exact_mod_cast hd
  have hd₂ : (d:ℝ) ≤ (K:ℝ)^5 := by
    exact_mod_cast hd'.trans (Nat.pow_le_pow_right hK (by decide : 4 ≤ 5))
  have hdp := hd'.trans ((Nat.pow_le_pow_right hK (by decide : 4 ≤ 20)).trans hp)
  have hh₁ : (1:ℝ) ≤ |(h:ℝ)| := by
    have hpos := abs_pos.mpr hh
    exact_mod_cast (show (1:ℤ) ≤ |h| by omega)
  let D := typeID b c h
  obtain ⟨hD,hD₁,hD₂,hD₃⟩ := typeID_bounds hb hc h
  have hD₄ : (1:ℝ) ≤ D*b := by unfold D; linarith
  have hu : (R:ℝ) ≤ typeID b c h * (b*p/d) := by
    apply (upper_end (hb.trans hc) hd hdp hR).trans
    rw [← mul_div_assoc, ← mul_assoc]
    gcongr
  have hs : (K:ℝ)^10 ≤ typeID b c h * (b*p/d) := by
    rw [← mul_div_assoc, ← mul_assoc, le_div_iff₀ hd₀]
    apply le_trans _ (le_mul_of_one_le_left hp'.le hD₄)
    exact_mod_cast (show K^10*d ≤ p by
      apply (Nat.mul_le_mul_left _ hd').trans
      rw [← pow_add]
      exact (Nat.pow_le_pow_right hK (by decide : 10+4 ≤ 20)).trans hp)
  have he : |(h:ℝ) * (p:ℝ)^2 / d| / (b*p/d)^2 = |(h:ℝ)| / b^2 * d := by
    rw [abs_div, abs_mul, abs_of_pos hd₀, abs_of_nonneg (sq_nonneg (p:ℝ))]
    field_simp
  have ht₀ : 1 / typeID b c h ≤ |(h:ℝ) * (p:ℝ)^2 / d| / (b*p/d)^2 := by
    rw [he]
    calc
      _ ≤ 1/b^2 := div_le_div_of_nonneg_left zero_le_one (by positivity) hD₁
      _ ≤ |(h:ℝ)|/b^2 := by gcongr
      _ ≤ _ := le_mul_of_one_le_right (by positivity) hd₁
  have ht₁ : |(h:ℝ) * (p:ℝ)^2 / d| / (b*p/d)^2 ≤ typeID b c h * K^5 := by
    rw [he]
    gcongr
  simp_rw [phase_mul]
  apply (reciprocal hK (by positivity) hD (lower_end hb hd hL) hu ht₀ ht₁ hs).trans
  unfold typeIConstant
  rw [← mul_div_assoc, ← mul_assoc, div_div]

end A211384Box
