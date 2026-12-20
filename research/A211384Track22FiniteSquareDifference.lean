import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

/-!
# An explicit finite-difference estimate for real powers

For 0≤λ≤k and x≥16k², the 2k-th forward difference of x^λ has
absolute value at most 1/4. Each use of the mean value theorem
lowers the exponent by one.
-/
namespace A211384Rounding

def scaleDiff (b : ℝ) (f : ℝ → ℝ) : ℕ → ℝ → ℝ
  | 0 => f
  | j+1 => fun x => scaleDiff b f j (x+b) - scaleDiff b f j x

private theorem scaleDiff.deriv (s : ℝ) (j : ℕ) {x : ℝ} (hx : 0<x) :
    HasDerivAt (scaleDiff 1 (fun y => y^s) j)
      (s*scaleDiff 1 (fun y => y^(s-1)) j x) x := by
  induction j generalizing x with
  | zero => exact Real.hasDerivAt_rpow_const (.inl hx.ne')
  | succ j ih =>
    rw [scaleDiff,scaleDiff,mul_sub]
    exact ((ih (show 0<x+1 by linarith)).comp_add_const x 1).sub (ih hx)

private theorem scaleDiff.bound {s x : ℝ} {k j : ℕ}
    (hx : 1≤x) (h₁ : -(2*(k:ℝ))≤s-j) (h₂ : s-j≤-(k:ℝ)) (hj : j≤2*k) :
    |scaleDiff 1 (fun y => y^s) j x| ≤ (2*(k:ℝ))^j * x^(-(k:ℝ)) := by
  have hx₀ : 0<x := by linarith
  induction j generalizing s x with
  | zero =>
    simp only [Nat.cast_zero, sub_zero] at h₂
    rw [scaleDiff,pow_zero,one_mul,abs_of_pos (Real.rpow_pos_of_pos hx₀ _)]
    exact Real.rpow_le_rpow_of_exponent_le (by linarith) h₂
  | succ j ih =>
    let f := scaleDiff 1 (fun y => y^s) j
    let g := fun y => s * scaleDiff 1 (fun y => y^(s-1)) j y
    have hd : ∀ y, 0<y → HasDerivAt f (g y) y := fun _ h => scaleDiff.deriv s j h
    obtain ⟨c,hc,he⟩ := exists_hasDerivAt_eq_slope f g (show x<x+1 by linarith)
      (fun y hy => (hd _ (lt_of_lt_of_le hx₀ hy.1)).continuousAt.continuousWithinAt)
      (fun y hy => hd _ (lt_trans hx₀ hy.1))
    rw [show x+1-x=1 by ring, div_one] at he
    have hj' : (j:ℝ)+1≤2*(k:ℝ) := by exact_mod_cast hj
    rw [Nat.cast_succ] at h₁ h₂
    have hs : |s|≤2*(k:ℝ) := abs_le.mpr ⟨by linarith,by linarith⟩
    have ht := ih (s:=s-1) (le_trans hx hc.1.le) (by linarith) (by linarith) (by omega) (lt_trans hx₀ hc.1)
    have hu := Real.rpow_le_rpow_of_nonpos hx₀ hc.1.le (show -(k:ℝ)≤0 by simp)
    rw [scaleDiff]
    change |f (x+1)-f x|≤_
    rw [←he,show g c=s * scaleDiff 1 (fun y => y^(s-1)) j c from rfl, abs_mul,
      pow_succ',mul_assoc]
    exact mul_le_mul hs (le_trans ht (mul_le_mul_of_nonneg_left hu (by positivity)))
      (abs_nonneg _) (by positivity)

theorem scaleDiff.rpow {s x : ℝ} {k : ℕ} (h : 1≤k)
    (hx : 16*(k:ℝ)^2≤x) (hs : 0≤s) (ht : s≤k) :
    |scaleDiff 1 (fun y => y^s) (2*k) x| ≤ 1/4 := by
  have hk : 1≤(k:ℝ) := by exact_mod_cast h
  have hp : 1≤x := by nlinarith
  have hb := scaleDiff.bound (s:=s) (j:=2*k) (k:=k)
    hp (by push_cast;linarith) (by push_cast;linarith) le_rfl
  have hu : (2*(k:ℝ))^2≤x/4 := by nlinarith
  rw [pow_mul,Real.rpow_neg (by linarith : 0≤x),Real.rpow_natCast,←div_eq_mul_inv,
      ←div_pow] at hb
  have hq : (2*(k:ℝ))^2/x≤1/4 := (div_le_iff₀ (by linarith : 0<x)).mpr (by linarith)
  exact le_trans hb (le_trans (pow_le_pow_left₀ (div_nonneg (sq_nonneg _) (by linarith)) hq k)
    (pow_le_of_le_one (by norm_num) (by norm_num) (by omega)))

end A211384Rounding
#print axioms A211384Rounding.scaleDiff.rpow
