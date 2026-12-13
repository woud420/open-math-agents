import A211384BoxTypeI

/-!
# Off-diagonal inner sum for Type II

Two distinct indices d < e in a block of K consecutive indices give
a reciprocal phase with coefficient h p² (e−d)/(de). At scale bp/d
the derivative has absolute value |h|(e−d)d/(b²e).
-/

noncomputable section
namespace A211384Box
open Finset
open scoped ComplexConjugate

def typeIID (b c C : ℝ) (h : ℤ) := 2*b^2 + (c+C)/b + |(h:ℝ)|/b^2

def typeIIConstant (b c C : ℝ) (h : ℤ) := reciprocalConstant (typeIID b c C h) * b

theorem typeIID_bounds {b c C : ℝ} (hb : 0 < b) (hc : b < c) (hC : 1 ≤ C) (h : ℤ) :
    0 < typeIID b c C h ∧ 2*b^2 ≤ typeIID b c C h ∧
      c+C ≤ typeIID b c C h * b ∧ |(h:ℝ)|/b^2 ≤ typeIID b c C h := by
  have hc' := hb.trans hc
  have h₁ := sq_pos_of_pos hb
  have h₂ : 0 < (c+C)/b := by positivity
  have h₃ : 0 ≤ |(h:ℝ)|/b^2 := by positivity
  unfold typeIID
  refine ⟨by linarith, by linarith, (div_le_iff₀ hb).mp ?_, by linarith⟩
  linarith

theorem typeIIConstant_nonneg {b c C : ℝ} (hb : 0 < b) (hc : b < c) (hC : 1 ≤ C) (h : ℤ) :
    0 ≤ typeIIConstant b c C h :=
  (mul_pos (reciprocalConstant_pos (typeIID_bounds hb hc hC h).1) hb).le

private theorem square_scale {p d e K : ℕ} {C : ℝ}
    (hC : 1 ≤ C) (hp : K^20 ≤ p) (he : d < e) (hep : (e:ℝ)^2 ≤ C*p) :
    (K:ℝ)^10 * d ≤ C*p := by
  have hd₂ : (d:ℝ)^2 ≤ C*p := (pow_le_pow_left₀ (by positivity)
    (Nat.cast_le.mpr he.le) 2).trans hep
  have hk₂ : ((K:ℝ)^10)^2 ≤ C*p := by
    rw [← pow_mul]
    apply le_trans _ (le_mul_of_one_le_left (by positivity) hC)
    exact_mod_cast hp
  nlinarith [sq_nonneg ((K:ℝ)^10 - d)]

private theorem typeII_upper {p d e R : ℕ} {b c C : ℝ} {h : ℤ}
    (hb : 0 < b) (hc : b < c) (hC : 1 ≤ C) (hd : 0 < d)
    (he : d < e) (hep : (e:ℝ)^2 ≤ C*p) (hR : R ≤ ⌊c*p⌋₊/d + 1) :
    (R:ℝ) ≤ typeIID b c C h * (b*p/d) := by
  have hd' : (0:ℝ) < d := by positivity
  have h₁ : R*d ≤ ⌊c*p⌋₊+d := by
    apply (Nat.mul_le_mul_right d hR).trans
    rw [Nat.add_mul,one_mul]
    exact Nat.add_le_add_right (Nat.div_mul_le_self ..) _
  have h₂ : (R:ℝ)*d ≤ (⌊c*p⌋₊:ℝ)+d := by exact_mod_cast h₁
  have hdp : (d:ℝ) ≤ C*p := by
    have h₀ : (1:ℝ) ≤ e := by exact_mod_cast (show 1 ≤ e by omega)
    have h₃ : (d:ℝ) ≤ e := by exact_mod_cast he.le
    nlinarith
  have hc' := hb.trans hc
  rw [← mul_div_assoc, ← mul_assoc, le_div_iff₀ hd']
  apply le_trans _ (mul_le_mul_of_nonneg_right (typeIID_bounds hb hc hC h).2.2.1
    (Nat.cast_nonneg p))
  linarith [Nat.floor_le (by positivity : 0 ≤ c*p)]

def difference (h : ℤ) (p d e : ℕ) : ℝ :=
  (h:ℝ) * (p:ℝ)^2 * ((e:ℝ)-d) / ((d:ℝ)*e)

theorem cross_phase (h : ℤ) (p m : ℕ) {d e : ℕ} (hd : 0 < d) (he : d < e) :
    E (h * phase p (d*m)) * conj (E (h * phase p (e*m))) =
      E (difference h p d e / m) := by
  have he' := hd.trans he
  rw [E_conj, ← E_add, ← sub_eq_add_neg, phase_mul, phase_mul, ← sub_div]
  unfold difference
  congr 2
  field_simp

private theorem derivative {b : ℝ} {p d e : ℕ} (hb : 0 < b) (hp : 0 < p)
    (hd : 0 < d) (he : d < e) (h : ℤ) :
    |difference h p d e| / (b*p/d)^2 = |(h:ℝ)| / b^2 * (((e:ℝ)-d) * d / e) := by
  have he' := hd.trans he
  have h₁ : (0:ℝ) < e-d := sub_pos.mpr (by exact_mod_cast he)
  unfold difference
  rw [abs_div, abs_mul, abs_mul, abs_of_pos h₁, abs_of_pos (by positivity : (0:ℝ)<d*e),
    abs_of_nonneg (sq_nonneg (p:ℝ))]
  field_simp

theorem typeII {b c C : ℝ} {h : ℤ} {p d e K L R : ℕ}
    (hb : 0 < b) (hc : b < c) (hC : 1 ≤ C) (hh : h ≠ 0) (hK : 0 < K) (hp : K^20 ≤ p)
    (hd : K ≤ d) (he : d < e) (hed : e ≤ d+K) (hep : (e:ℝ)^2 ≤ C*p)
    (hL : ⌊b*p⌋₊/d + 1 ≤ L) (hR : R ≤ ⌊c*p⌋₊/d + 1) :
    ‖∑ m ∈ Ico L R, E (h * phase p (d*m)) * conj (E (h * phase p (e*m)))‖ ≤
      typeIIConstant b c C h * p / ((d:ℝ)*K) := by
  have hp₀ : 0 < p := (pow_pos hK 20).trans_le hp
  have hd₀ := hK.trans_le hd
  have he₀ := hd₀.trans he
  have hd' : (0:ℝ) < d := by positivity
  have he' : (0:ℝ) < e := by positivity
  have hgap : 1 ≤ (e:ℝ) - d := by
    rw [le_sub_iff_add_le]
    exact_mod_cast (show 1+d ≤ e by omega)
  have hh₁ : (1:ℝ) ≤ |(h:ℝ)| := by
    have hpos := abs_pos.mpr hh
    exact_mod_cast (show (1:ℤ) ≤ |h| by omega)
  let D := typeIID b c C h
  obtain ⟨hD,hD₁,hD₂,hD₃⟩ := typeIID_bounds hb hc hC h
  have hD₄ : C ≤ D*b := by unfold D; linarith
  have hu := typeII_upper (h:=h) hb hc hC hd₀ he hep hR
  have hs : (K:ℝ)^10 ≤ D * (b*p/d) := by
    rw [← mul_div_assoc, ← mul_assoc, le_div_iff₀ hd']
    exact (square_scale hC hp he hep).trans (mul_le_mul_of_nonneg_right hD₄ (by positivity))
  have hlo : (1:ℝ)/2 ≤ ((e:ℝ)-d)*d/e := by
    rw [le_div_iff₀ he']
    apply le_trans _ (le_mul_of_one_le_left hd'.le hgap)
    linarith [show (e:ℝ) ≤ 2*d by exact_mod_cast (show e ≤ 2*d by omega)]
  have hhi : ((e:ℝ)-d)*d/e ≤ (K:ℝ)^5 := by
    apply le_trans _ (le_self_pow₀ (by exact_mod_cast hK : (1:ℝ) ≤ K) (by decide : 5 ≠ 0))
    rw [div_le_iff₀ he']
    exact mul_le_mul (sub_le_iff_le_add'.mpr (by exact_mod_cast hed)) (by exact_mod_cast he.le)
      hd'.le (by positivity)
  have ht₀ : 1/D ≤ |difference h p d e| / (b*p/d)^2 := by
    rw [derivative hb hp₀ hd₀ he]
    calc
      _ ≤ 1/(2*b^2) := div_le_div_of_nonneg_left zero_le_one (by positivity) hD₁
      _ = 1/b^2 * (1/2) := by ring
      _ ≤ _ := by gcongr
  have ht₁ : |difference h p d e| / (b*p/d)^2 ≤ D*K^5 := by
    rw [derivative hb hp₀ hd₀ he]
    exact mul_le_mul hD₃ hhi (by linarith) hD.le
  simp_rw [cross_phase h p _ hd₀ he]
  apply (reciprocal hK (by positivity) hD (lower_end hb hd₀ hL) hu ht₀ ht₁ hs).trans
  unfold typeIIConstant
  rw [← mul_div_assoc, ← mul_assoc, div_div]

end A211384Box
