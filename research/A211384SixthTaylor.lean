import A211384SixthError

/-!
# An additional small linear form at the positive sixth root

Set E = A C⁶, W = B F⁶, α⁶ = B/A, y = αF, x = C−y.
The polynomial P below approximates 4(E−W)²/(A(E+W)).
Its first neglected term has order eight in x, rather than seven.
The error of the resulting form 4L−A P is bounded by
16D/H + 22000 E (2/H)^8.
-/

namespace A211384Sixth
set_option maxHeartbeats 1800000

def poly (x y : ℝ) :=
  72*x^2*y^4+144*x^3*y^3-42*x^4*y^2-114*x^5*y+521*x^6

private def remainder (x y : ℝ) :=
  3861*y^4+7722*x*y^3+6825*x^2*y^2+2964*x^3*y+517*x^4

private theorem identity (x y : ℝ) :
    ((x+y)^6+y^6)*poly x y = 4*((x+y)^6-y^6)^2+x^8*remainder x y := by
  unfold poly remainder
  ring

private theorem estimate {x y H : ℝ} (hx : 0≤x) (hy : 0≤y)
    (hH : 0<H) (he : H*((x+y)^6-y^6) ≤ (x+y)^6+y^6) :
    H*x ≤ 2*(x+y) := by
  by_cases hz : x+y=0
  · nlinarith only [hz,show x=0 by linarith,congrArg (H*·) (show x=0 by linarith)]
  have hp : 0<x+y := lt_of_le_of_ne (by positivity) (Ne.symm hz)
  have h₁ : y^6 ≤ (x+y)^6 := pow_le_pow_left₀ hy (by linarith) 6
  have h₂ : x*(x+y)^5 ≤ (x+y)^6-y^6 := by
    have h₃ := pow_le_pow_left₀ hy (show y≤x+y by linarith) 5
    nlinarith only [mul_le_mul_of_nonneg_left h₃ hy]
  apply le_of_mul_le_mul_right _ (pow_pos hp 5)
  nlinarith only [mul_le_mul_of_nonneg_left h₂ hH.le,he,h₁]

private theorem remainder_bound {x y H : ℝ} (hx : 0≤x) (hy : 0≤y)
    (hH : 0<H) (h : H*x ≤ 2*(x+y)) :
    x^8*remainder x y ≤ 22000*(x+y)^12*(2/H)^8 := by
  have h₁ : remainder x y ≤ 22000*(x+y)^4 := by
    have h₂ : x≤x+y := by linarith
    have h₃ : y≤x+y := by linarith
    unfold remainder
    calc
      _ ≤ 3861*(x+y)^4+7722*(x+y)*(x+y)^3+
          6825*(x+y)^2*(x+y)^2+2964*(x+y)^3*(x+y)+517*(x+y)^4 := by gcongr
      _ ≤ _ := by nlinarith only [show 0≤(x+y)^4 by positivity]
  have h₂ : x ≤ (x+y)*(2/H) := by field_simp; linarith only [h]
  calc
    _ ≤ ((x+y)*(2/H))^8*(22000*(x+y)^4) := by
      have hr : 0 ≤ remainder x y := by unfold remainder;positivity
      gcongr
    _ = _ := by ring


private theorem conversion {A H E W D L x y : ℝ} (ha : 0<A) (hh : 0<H)
    (hx : 0≤x) (hy : 0≤y) (he : E=A*(x+y)^6) (hw : W=A*y^6)
    (hd : 0≤D) (hp : 0<E) (h₁ : E+2*D=W+H*L) (h₂ : E+W+H*D=H^2*L) :
    H*x ≤ 2*(x+y) ∧
    |4*L-A*poly x y| ≤ 16*D/H+22000*E*(2/H)^8 := by
  have h₃ : H*(E-W) ≤ E+W := by
    nlinarith only [h₂,congrArg (H*·) h₁,mul_nonneg hh.le hd]
  have h₄ : H*x ≤ 2*(x+y) := by
    apply estimate hx hy hh
    apply le_of_mul_le_mul_left _ ha
    rw [he,hw] at h₃
    nlinarith only [h₃]
  refine ⟨h₄,?_⟩
  have h₅ : 0≤E-W := by
    rw [he,hw]
    exact sub_nonneg.mpr (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ hy (by linarith) 6) ha.le)
  have h₆ : 0≤W := by rw [hw];positivity
  have h₇ : 0≤E := by linarith
  have h₈ : (E+W)*L-(E-W)^2=3*D*H*L-4*D^2 := by
    have h₉ : E-W=H*L-2*D := by linarith
    rw [h₉]
    nlinarith only [congrArg (L*·) h₂]
  have h₉ : 0≤3*D*H*L-4*D^2 := by
    nlinarith only [congrArg (D*·) h₁,mul_nonneg hd h₅,sq_nonneg D]
  have h₁₀ : H*(3*D*H*L-4*D^2) ≤ 4*D*(E+W) := by
    nlinarith only [congrArg (D*·) h₂,mul_nonneg hd (add_nonneg h₇ h₆),
      mul_nonneg hh.le (sq_nonneg D)]
  have h₁₁ : (E+W)*(A*poly x y)=4*(E-W)^2+A^2*(x^8*remainder x y) := by
    rw [he,hw]
    nlinarith only [congrArg ((A^2)*·) (identity x y)]
  have h₁₂ : 0≤A^2*(x^8*remainder x y) := by unfold remainder;positivity
  have h₁₃ : A^2*(x^8*remainder x y) ≤ 22000*E^2*(2/H)^8 := by
    rw [he]
    nlinarith only [mul_le_mul_of_nonneg_left (remainder_bound hx hy hh h₄) (sq_nonneg A)]
  have h₁₄ : 0≤22000*E*(2/H)^8 := by positivity
  have hsum : 0<E+W := by positivity
  have h₁₅ : 3*D*H*L-4*D^2 ≤ (4*D/H)*(E+W) := by
    field_simp
    nlinarith only [h₁₀]
  have hcorr : 4*(3*D*H*L-4*D^2) ≤ (16*D/H)*(E+W) := by
    calc
      _ ≤ 4*((4*D/H)*(E+W)) := mul_le_mul_of_nonneg_left h₁₅ (by norm_num)
      _ = _ := by ring
  have h₁₆ := mul_nonneg h₁₄ h₆
  have h₁₇ := mul_nonneg (show 0≤16*D/H by positivity) hsum.le
  have h₁₈ := mul_nonneg h₁₄ hsum.le
  rw [abs_le]
  constructor <;> apply le_of_mul_le_mul_left _ hsum <;>
    nlinarith only [h₈,h₉,h₁₁,h₁₂,h₁₃,h₁₅,h₁₆,h₁₇,h₁₈,hcorr]

theorem taylor {A B C F H D L : ℕ} {α : ℝ}
    (ha : 0<A) (hh : 0<H) (hc : 0<C)
    (hα : 0<α) (hα' : α^6=(B:ℝ)/A)
    (h₁ : A*C^6+2*D=B*F^6+H*L) (h₂ : A*C^6+B*F^6+H*D=H^2*L)
    (h₃ : B*F^6 ≤ A*C^6) :
    let x := (C:ℝ)-α*F
    let y := α*F
    0≤x ∧ H*x ≤ 2*C ∧
    |4*(L:ℝ)-A*poly x y| ≤ 16*D/H+22000*(A*C^6)*(2/(H:ℝ))^8 := by
  intro x y
  have hA : 0<(A:ℝ) := by positivity
  have hB : (B:ℝ)*F^6=A*y^6 := by
    unfold y
    rw [mul_pow,hα']
    field_simp
  have hC : (A:ℝ)*C^6=A*(x+y)^6 := by
    unfold x y
    rw [sub_add_cancel]
  have hx : 0≤x := by
    have h₄ : y^6 ≤ (C:ℝ)^6 := by
      apply le_of_mul_le_mul_left _ hA
      rw [←hB]
      exact_mod_cast h₃
    exact sub_nonneg.mpr (le_of_not_gt fun h =>
      h₄.not_gt (pow_lt_pow_left₀ h (by positivity) (by decide : 6≠0)))
  have hy : 0≤y := by unfold y;positivity
  obtain ⟨h₄,h₅⟩ := conversion (D:=D) (H:=H) (L:=L) hA (by positivity) hx hy hC hB
    (by positivity) (by positivity) (by exact_mod_cast h₁) (by exact_mod_cast h₂)
  have h₆ : x+y=(C:ℝ) := by unfold x y;ring
  rw [h₆] at h₄
  exact ⟨hx,h₄,h₅⟩

end A211384Sixth
