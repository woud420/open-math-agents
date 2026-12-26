import A211384Track22RecoverScaleStrip

/-!
# Approximating each of a family of rational slopes
-/

namespace A211384Rounding.LastFall

variable {n p q z x y i j u v t b d c k l r s w : ℕ}

open Finset
variable {J B A : ℕ} {μ : ℝ}

structure ScaleSample (k J B b : ℕ) (μ : ℝ) : Prop where
  word : ScaleWord k μ
  above : 1+60/J ≤ μ
  below : μ ≤ 1+100/J
  strips : ∀ p : ℕ, ∃ A u, b.Coprime A ∧ ∀ x < B,
    strip A b J u x → ∃ t, ScaleFit μ J (p+x) t

theorem strip_cover (hj : 100 ≤ J) (hb : J ≤ b) (hg : 1+60/J ≤ μ)
    (hl : 12*A/(b:ℝ) ≤ μ) (hu : μ ≤ 12*A/(b:ℝ)+1/B/J)
    (p : ℕ) : ∃ u, ∀ x < B, strip A b J u x → ∃ t, ScaleFit μ J (p+x) t := by
  have h₁ : (0:ℝ) < b := by exact_mod_cast (by omega : 0 < b)
  have h₂ : (0:ℝ) < J := by exact_mod_cast (by omega : 0 < J)
  obtain ⟨u,he,hf⟩ := strip_offset hj hb hg p
  refine ⟨u,?_⟩
  intro x hx hs
  have h₃ : (x:ℝ) ≤ B := by exact_mod_cast hx.le
  have h₄ : (0:ℝ) < B := by exact_mod_cast (Nat.zero_lt_of_lt hx)
  let m := (u+A*x)/b
  let r := (u+A*x)%b
  have hm : (u:ℝ)/b+(A:ℝ)*x/b = (m:ℝ)+(r:ℝ)/b := by
    have hi : (u:ℝ)+A*x = (m:ℝ)*b+r := by
      exact_mod_cast (show u+A*x=m*b+r by rw [Nat.add_comm (m*b)];exact (Nat.mod_add_div' _ _).symm)
    rw [←add_div,hi,add_div,mul_div_cancel_right₀ _ h₁.ne']
  have hr : (r:ℝ)/b ≤ 1/J := by
    rw [div_le_div_iff₀ h₁ h₂,one_mul]
    exact_mod_cast (Nat.mul_le_mul_right J (show r ≤ b/J from Nat.le_of_lt hs)).trans
      (Nat.div_mul_le_self _ _)
  have ht := mul_le_mul_of_nonneg_right hl (Nat.cast_nonneg x)
  have hv := mul_le_mul_of_nonneg_right hu (Nat.cast_nonneg x)
  have hh : 1/(B:ℝ)/J*x ≤ 1/J := by
    rw [div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right
      ((mul_le_mul_of_nonneg_left h₃ (by positivity)).trans_eq (div_mul_cancel₀ _ h₄.ne')) h₂.le
  apply strip_fit (m:=m) hj hg
  · rw [Nat.cast_add]
    simp only [div_eq_mul_inv] at he ht hm ⊢
    linarith only [ht,he,hm,(by positivity : (0:ℝ) ≤ r*(b:ℝ)⁻¹)]
  rw [Nat.cast_add]
  simp only [div_eq_mul_inv] at hf hv hh hm hr ⊢
  linarith only [hf,hv,hh,hm,hr,(by positivity : 0 ≤ (J:ℝ)⁻¹)]

end A211384Rounding.LastFall

#print axioms A211384Rounding.LastFall.strip_cover
