import Mathlib

/-!
# A discriminant obstruction for the upper square divisor

Two remainders z and b arise after reducing the upper square modulo H
and H−1. Eliminating H leaves a quadratic in n. Its discriminant,
after clearing a square, differs from an explicit square by a linear
polynomial in w. For w large the difference lies in a square gap.
-/

namespace A211384Bridge.UpperRemainder

set_option maxHeartbeats 2500000
set_option exponentiation.threshold 10000

variable {n w z b D M : ℤ}

def approx (w z b D : ℤ) :=
   5000*z^2*w^2-200*z*b*w+4000*z^3+1200*z*D*b-4*b^2

def error (w z b D : ℤ) :=
   13600000*z^4*D*b+1190000*z^2*D^2*b^2+16*b^4+
     (14400000*z^4*b+520000*z^2*D*b^2+1600*z*b^3)*w-
     1032000*z^3*b^2-9600*z*D*b^3

private theorem identity
    (he : b*((n+w)^2-n*D-z) =
       z*(10*n*w^2+8*w^3+7*w^2*D+8*z*(n-D-w))) :
    (500*z*(2*b*n+2*b*w-b*D-10*z*w^2-8*z^2))^2+error w z b D =
      approx w z b D ^ 2 := by
  unfold error approx
  linear_combination 1000000*z^2*b*he

private theorem small {a c d f : ℕ} (hM : 100000000≤M) (hD : 1≤D) (hD' : D≤M)
    (hz : 1≤z) (hz' : z≤M) (hb : 1≤b) (hb' : b≤M) (hw : M^10≤w)
    (ha : a+c+d≤6) (hf : f≤1) :
    z^a*D^c*b^d*w^f*100000000≤w^2 := by
  have h₀ : 1≤M := by omega
  have h₁ : 1≤w := (one_le_pow₀ h₀).trans hw
  calc
    _ ≤ M^a*M^c*M^d*w^1*M := by gcongr
    _ = M^(a+c+d+1)*w := by ring
    _ ≤ w*w := mul_le_mul_of_nonneg_right
      ((pow_le_pow_right₀ h₀ (show a+c+d+1≤10 by omega)).trans hw) (by omega)
    _ = _ := by ring

private theorem range (hM : 100000000≤M) (hD : 1≤D) (hD' : D≤M)
    (hz : 1≤z) (hz' : z≤M) (hb : 1≤b) (hb' : b≤M) (hw : M^10≤w) :
    0<error w z b D ∧ error w z b D < approx w z b D := by
  have h₀ : 1≤M := by omega
  have h₁ : 1≤w := (one_le_pow₀ h₀).trans hw
  have h₂ : 1≤z^4*b := one_le_mul_of_one_le_of_one_le (one_le_pow₀ hz) hb
  have h₃ : z^3*b^2≤w := by
    calc
      _ ≤ M^3*M^2 := by gcongr
      _ = M^5 := by ring
      _ ≤ w := (pow_le_pow_right₀ h₀ (by decide : 5≤10)).trans hw
  have h₄ : z*D*b^3≤w := by
    calc
      _ ≤ M*M*M^3 := by gcongr
      _ = M^5 := by ring
      _ ≤ w := (pow_le_pow_right₀ h₀ (by decide : 5≤10)).trans hw
  have h₅ : 0<w := by omega
  have h₆ : 0<z := by omega
  have h₇ : 0<b := by omega
  have h₈ : 0<D := by omega
  unfold error approx
  constructor
  · linarith only [h₃,h₄,mul_le_mul_of_nonneg_right h₂ h₅.le,h₅,
      show 0≤z^4*D*b by positivity,show 0≤z^2*D^2*b^2 by positivity,
      show 0≤b^4 by positivity,show 0≤z^2*D*b^2*w by positivity,show 0≤z*b^3*w by positivity]
  have h₉ := fun {a c d f : ℕ} (ha : a+c+d≤6) (hf : f≤1) =>
    small hM hD hD' hz hz' hb hb' hw ha hf
  linarith only [h₉ (by decide : 4+1+1≤6) (by decide : 0≤1),
    h₉ (by decide : 2+2+2≤6) (by decide : 0≤1),
    h₉ (by decide : 0+0+4≤6) (by decide : 0≤1),
    h₉ (by decide : 4+0+1≤6) (by decide : 1≤1),
    h₉ (by decide : 2+1+2≤6) (by decide : 1≤1),
    h₉ (by decide : 1+0+3≤6) (by decide : 1≤1),
    h₉ (by decide : 1+0+1≤6) (by decide : 1≤1),
    h₉ (by decide : 0+0+2≤6) (by decide : 0≤1),
    mul_le_mul_of_nonneg_right (show 1≤z^2 from one_le_pow₀ hz) (sq_nonneg w),
    show 0<w^2 by positivity,show 0≤z^3*b^2 by positivity,show 0≤z*D*b^3 by positivity,
    show 0≤z^3 by positivity,show 0≤z*D*b by positivity]

private theorem gap {s f a : ℤ} (hf : 0<f) (hf' : f<a) (he : s^2+f=a^2) : False := by
  have h₀ : |s| < a := by
    apply lt_of_pow_lt_pow_left₀ 2 (by omega)
    rw [sq_abs]
    omega
  have h₁ : |s| ≤ a-1 := by omega
  have h₂ := pow_le_pow_left₀ (abs_nonneg s) h₁ 2
  rw [sq_abs] at h₂
  linarith only [h₂,he,hf,hf']

theorem exclude (hM : 100000000≤M) (hD : 1≤D) (hD' : D≤M)
    (hz : 1≤z) (hz' : z≤M) (hb : 1≤b) (hb' : b≤M) (hw : M^10≤w)
    (he : b*((n+w)^2-n*D-z) =
       z*(10*n*w^2+8*w^3+7*w^2*D+8*z*(n-D-w))) : False := by
  obtain ⟨h₁,h₂⟩ := range hM hD hD' hz hz' hb hb' hw
  exact gap h₁ h₂ (identity he)

end A211384Bridge.UpperRemainder
