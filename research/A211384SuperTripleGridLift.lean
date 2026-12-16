import A211384SuperTripleGridDifference

/-!
# Interpolating a tripling quotient at nine earlier bases
-/
namespace SuperGrowth.Triple
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 Filter
set_option maxHeartbeats 3500000
set_option maxRecDepth 24000

variable {p q r x y z d N G C l B t : ℕ}


namespace Uniform.Grid

open Seven
variable {u v m n k : ℕ}


/-- Nine local conditions on indices of the form 3^i 5^j. -/
structure Local (v B : ℕ) : Prop where
  s₁ : Second 3 3 v B
  s₂ : Second 3 3 (3*v) B
  s₃ : Second 3 3 (9*v) B
  s₄ : Second 5 5 (3*v) B
  s₅ : Second 5 5 (15*v) B
  t₁ : Third 3 3 3 (25*v) B
  t₂ : Third 3 5 5 v B
  t₃ : Third 3 5 5 (5*v) B
  t₄ : Third 3 3 3 (75*v) B

theorem Local.interpolate (h : Local v B) (hv : 0<v) (hb : 0<B) :
    f (225*v) - f (75*v) ≤
      8*(f (375*v) - f (225*v)) +
      9*(f (2025*v) + f (225*v) - 2*f (675*v)) + 36*L B := by
  have h₃ : 0<3 := by decide
  have h₅ : 0<5 := by decide
  have s₁ := h.s₁.log h₃ h₃ hv hb
  have s₂ := h.s₂.log h₃ h₃ (by omega) hb
  have s₃ := h.s₃.log h₃ h₃ (by omega) hb
  have s₄ := h.s₄.log h₅ h₅ (by omega) hb
  have s₅ := h.s₅.log h₅ h₅ (by omega) hb
  have t₁ := h.t₁.log h₃ h₃ h₃ (by omega) hb
  have t₂ := h.t₂.log h₃ h₅ h₅ hv hb
  have t₃ := h.t₃.log h₃ h₅ h₅ (by omega) hb
  have t₄ := h.t₄.log h₃ h₃ h₃ (by omega) hb
  norm_num only [← Nat.mul_assoc,Nat.reduceMul] at s₁ s₂ s₃ s₄ s₅ t₁ t₂ t₃ t₄
  have a₁ := f_mono (by omega : 0<75*v) (by omega : 75*v≤81*v)
  have a₂ := f_mono (by omega : 0<81*v) (by omega : 81*v≤125*v)
  linarith only [s₁,s₂,s₃,s₄,s₅,t₁,t₂,t₃,t₄,a₁,a₂]

theorem Local.bound (h : Local v B) (hv : 0<v) (hb : 0<B) (hc : 0<C)
    (hp : 375*v≤p) (hw : a (2025*v)*a p ≤ C*(a (675*v)*a (675*v))) :
    Q 3 (75*v) ≤ B^36*C^9 := by
  have hp₀ := apos (by omega : 0<p)
  have h₁ := apos (by omega : 0<2025*v)
  have h₂ := apos (by omega : 0<675*v)
  have h₃ := L_mono (Nat.mul_pos h₁ hp₀) hw
  rw [L_mul h₁ hp₀,L_mul hc (Nat.mul_pos h₂ h₂),L_mul h₂ h₂] at h₃
  have h₄ := f_mono (by omega : 0<375*v) hp
  have h₅ := f_mono (by omega : 0<225*v) (by omega : 225*v≤375*v)
  have h₀ := f_mono (by omega : 0<75*v) (by omega : 75*v≤225*v)
  have h₆ := h.interpolate hv hb
  have h₇ : f (225*v) - f (75*v) ≤ 36*L B + 9*L C := by
    unfold f at h₀ h₄ h₅ h₆ ⊢
    linarith only [h₀,h₃,h₄,h₅,h₆]
  have h₂ := apos (by omega : 0<225*v)
  apply Nat.le_of_mul_le_mul_right _ (apos (by omega : 0<75*v))
  rw [mul_Q,←mul_assoc 3 75,show (3:ℕ)*75 = 225 by rfl]
  have h₈ := Nat.mul_pos (Nat.mul_pos (Nat.pow_pos hb (n:=36)) (Nat.pow_pos hc (n:=9)))
    (apos (by omega : 0<75*v))
  suffices hh : L (a (225*v)) ≤ L (B^36*C^9*a (75*v)) by
    exact_mod_cast (Real.log_le_log_iff (by exact_mod_cast h₂ : (0:ℝ)<a (225*v))
      (by exact_mod_cast h₈ : (0:ℝ)<((B^36*C^9*a (75*v) : ℕ):ℝ))).mp hh
  rw [L_mul (Nat.mul_pos (Nat.pow_pos hb) (Nat.pow_pos hc)) (apos (by omega : 0<75*v)),
    L_mul (Nat.pow_pos hb) (Nat.pow_pos hc)]
  unfold f L at *
  rw [Nat.cast_pow,Nat.cast_pow,Real.log_pow,Real.log_pow]
  push_cast
  linarith only [h₇]

end Uniform.Grid
end SuperGrowth.Triple
#print axioms SuperGrowth.Triple.Uniform.Grid.Local.interpolate
#print axioms SuperGrowth.Triple.Uniform.Grid.Local.bound
