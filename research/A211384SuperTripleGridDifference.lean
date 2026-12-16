import A211384SuperTripleGridPrice

/-!
# Two and three differences of the logarithms
-/
namespace SuperGrowth.Triple
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 Filter
set_option maxHeartbeats 3500000
set_option maxRecDepth 24000

variable {p q r x y z d N G C l B t : ℕ}


namespace Uniform.Grid

open Seven
variable {u v m n k : ℕ}



/-- Nonnegative mixed second difference, allowing a multiplicative factor B. -/
def Second (x y v B : ℕ) :=
  a (x*v)*a (y*v) ≤ B*(a (x*y*v)*a v)

/-- Nonnegative mixed third difference with the same error allowance. -/
def Third (x y z v B : ℕ) :=
  a (x*y*v)*a (x*z*v)*a (y*z*v)*a v ≤
    B*(a (x*y*z*v)*a (x*v)*a (y*v)*a (z*v))

noncomputable def L (n : ℕ) := Real.log (n:ℝ)
noncomputable def f (n : ℕ) := L (a n)

theorem L_mul (hp : 0<p) (hq : 0<q) : L (p*q) = L p + L q := by
  unfold L
  rw [Nat.cast_mul,Real.log_mul (by positivity) (by positivity)]

theorem L_mono (hp : 0<p) (h : p≤q) : L p ≤ L q := by
  exact Real.log_le_log (by positivity) (by exact_mod_cast h)

theorem f_mono (hp : 0<p) (h : p≤q) : f p ≤ f q := L_mono (apos hp) (increasing.monotone h)

theorem Second.log (h : Second x y v B) (hx : 0<x) (hy : 0<y) (hv : 0<v) (hb : 0<B) :
    f (x*v) + f (y*v) ≤ L B + (f (x*y*v) + f v) := by
  have h₁ := apos (Nat.mul_pos hx hv)
  have h₂ := apos (Nat.mul_pos hy hv)
  have h₃ := apos (Nat.mul_pos (Nat.mul_pos hx hy) hv)
  have h₄ := apos hv
  have h₅ := L_mono (Nat.mul_pos h₁ h₂) h
  rw [L_mul h₁ h₂,L_mul hb (Nat.mul_pos h₃ h₄),L_mul h₃ h₄] at h₅
  exact h₅

theorem Third.log (h : Third x y z v B)
    (hx : 0<x) (hy : 0<y) (hz : 0<z) (hv : 0<v) (hb : 0<B) :
    f (x*y*v) + f (x*z*v) + f (y*z*v) + f v ≤
      L B + (f (x*y*z*v) + f (x*v) + f (y*v) + f (z*v)) := by
  have h₁ := apos (Nat.mul_pos (Nat.mul_pos hx hy) hv)
  have h₂ := apos (Nat.mul_pos (Nat.mul_pos hx hz) hv)
  have h₃ := apos (Nat.mul_pos (Nat.mul_pos hy hz) hv)
  have h₄ := apos hv
  have h₅ := apos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos hx hy) hz) hv)
  have h₆ := apos (Nat.mul_pos hx hv)
  have h₇ := apos (Nat.mul_pos hy hv)
  have h₈ := apos (Nat.mul_pos hz hv)
  have h₉ := L_mono (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos h₁ h₂) h₃) h₄) h
  rw [L_mul (Nat.mul_pos (Nat.mul_pos h₁ h₂) h₃) h₄,L_mul (Nat.mul_pos h₁ h₂) h₃,
    L_mul h₁ h₂,L_mul hb (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos h₅ h₆) h₇) h₈),
    L_mul (Nat.mul_pos (Nat.mul_pos h₅ h₆) h₇) h₈,L_mul (Nat.mul_pos h₅ h₆) h₇,L_mul h₅ h₆] at h₉
  exact h₉

end Uniform.Grid
end SuperGrowth.Triple
#print axioms SuperGrowth.Triple.Uniform.Grid.Second.log
#print axioms SuperGrowth.Triple.Uniform.Grid.Third.log
