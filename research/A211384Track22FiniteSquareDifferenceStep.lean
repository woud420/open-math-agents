import A211384Track22FiniteSquareDifference
import Mathlib.Tactic.LinearCombination

/-!
# Nonzero finite differences obstruct an exact dilation

If a function satisfies f(2x)=c f(x) on an interval with c distinct
from every power of two, it cannot have a vanishing k-th difference
there and throughout the doubled interval.
-/
namespace A211384Rounding

theorem scaleDiff.succ (b : ℝ) (f : ℝ → ℝ) (k : ℕ) (x : ℝ) :
    scaleDiff b f (k+1) x = scaleDiff b f k (x+b)-scaleDiff b f k x := rfl

private theorem scaleDiff.step (f : ℝ → ℝ) {k : ℕ} {x : ℝ}
    (h : ∀ i : ℕ, i<k → scaleDiff 1 f (k+1) (x+i) = 0) :
    scaleDiff 2 f k x = 2^k * scaleDiff 1 f k x := by
  induction k generalizing f with
  | zero => rw [scaleDiff,scaleDiff,pow_zero,one_mul]
  | succ k ih =>
    have hc (g : ℝ → ℝ) (b : ℝ) (t : ℕ) (y : ℝ) :
        scaleDiff b (scaleDiff b g 1) t y = scaleDiff b g (t+1) y := by
      induction t generalizing y with
      | zero => rfl
      | succ t ht => conv => lhs;rw [scaleDiff.succ,ht,ht]
                     rfl
    have hd (g : ℝ → ℝ) (b : ℝ) (t : ℕ) (y : ℝ) :
        scaleDiff b (scaleDiff 2 g 1) t y =
        scaleDiff b g t (y+2)-scaleDiff b g t y := by
      induction t generalizing y with
      | zero => rfl
      | succ t ht =>
        conv => lhs;rw [scaleDiff.succ,ht,ht]
        conv => rhs;rw [scaleDiff.succ,scaleDiff.succ]
        rw [show y+b+2=y+2+b by ring]
        ring
    have hh (i : ℕ) (hi : i<k) : scaleDiff 1 (scaleDiff 2 f 1) (k+1) (x+i) = 0 := by
      rw [hd]
      have h₁ := h i (by omega)
      have h₂ := h (i+1) (by omega)
      rw [scaleDiff.succ] at h₁ h₂
      rw [Nat.cast_succ,←add_assoc,show x+i+1+1=x+i+2 by ring] at h₂
      linarith
    rw [←hc,ih _ hh,hd]
    have h₀ := h 0 (by omega)
    rw [Nat.cast_zero,add_zero,scaleDiff.succ,scaleDiff.succ,scaleDiff.succ,
      show x+1+1=x+2 by ring] at h₀
    conv => rhs;rw [scaleDiff.succ]
    linear_combination (2:ℝ)^k * h₀

private theorem scaleDiff.scale (f : ℝ → ℝ) {k : ℕ} {c x : ℝ}
    (h : ∀ i : ℕ, i≤k → f (2*(x+i))=c*f (x+i)) :
    scaleDiff 2 f k (2*x)=c*scaleDiff 1 f k x := by
  induction k generalizing x with
  | zero => simpa [scaleDiff] using h 0 le_rfl
  | succ k ih =>
    have h₁ := ih (x:=x+1) (by
      intro i hi
      rw [show x+1+i=x+↑(i+1) by push_cast;ring]
      exact h _ (by omega))
    have h₂ := ih (x:=x) (by intro i hi;exact h _ (by omega))
    rw [scaleDiff.succ,scaleDiff.succ,show 2*x+2=2*(x+1) by ring,h₁,h₂,mul_sub]

private theorem scaleDiff.constant (f : ℝ → ℝ) {x : ℝ} {k : ℕ} {j : ℕ}
    (h : ∀ i : ℕ, i<j → scaleDiff 1 f (k+1) (x+i)=0) :
    scaleDiff 1 f k (x+j)=scaleDiff 1 f k x := by
  induction j with
  | zero => simp
  | succ j ih =>
    have ht := h j (by omega)
    rw [scaleDiff.succ] at ht
    rw [Nat.cast_succ,←add_assoc,sub_eq_zero.mp ht]
    exact ih (by intro i hi;exact h _ (by omega))

end A211384Rounding
#print axioms A211384Rounding.scaleDiff.step
#print axioms A211384Rounding.scaleDiff.scale
#print axioms A211384Rounding.scaleDiff.constant
