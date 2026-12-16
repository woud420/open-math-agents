import A211384SuperTripleGridModel

/-!
# The quotients on all multiples must be exact powers
-/
namespace SuperGrowth.Triple
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 Filter
set_option maxHeartbeats 3500000
set_option maxRecDepth 24000

variable {p q r x y z d N G C l B t : ℕ}


namespace Uniform.Grid

open Narrow
variable {u v m n k D : ℕ}


variable {w X Y Z i j : ℕ}


variable {b c s : ℕ}


variable {a' : ℝ}

theorem Tail.lower (h : Tail b s) (g : Good b s) (hx : 0<x)
    (hs : curve b s = L b*a') (hc : 0<a') : L x*a' ≤ row b (s*x)-row b s := by
  by_contra! he
  let e := (L x*a' - (row b (s*x)-row b s))/a'
  have he' : 0<e := div_pos (sub_pos.mpr he) hc
  have h₀ : 1<Real.exp e := by simpa using Real.exp_strictMono he'
  obtain ⟨n,hn⟩ := exists_nat_gt ((x:ℝ)/(Real.exp e - 1))
  have h₁ : (0:ℝ)<n := (div_pos (by positivity : (0:ℝ)<x) (by linarith)).trans hn
  have hn' : 0<n := by exact_mod_cast h₁
  have hb : 0<b := by have := h.pos;omega
  have hj : n<b^n := Nat.lt_pow_self h.pos
  let y := b^n/x+1
  have hy : 0<y := Nat.succ_pos _
  have h₂ : b^n < x*y := Nat.lt_mul_div_succ _ hx
  have h₃ : x*y≤b^n+x := by
    unfold y
    rw [mul_add,mul_one]
    exact Nat.add_le_add_right (Nat.mul_div_le _ _) _
  have h₄ := h.upper g hy hx hs hc
  have h₅ := h.mono (by positivity : 0<b^n) h₂.le
  have h₆ := h.move (by decide : 0<1) n
  rw [one_mul,mul_one,hs] at h₆
  have h₇ : L (x*y) < L (b^n) + e := by
    have h₈ := (div_lt_iff₀ (by linarith : 0<Real.exp e-1)).mp hn
    have h₉ := mul_le_mul_of_nonneg_right (by exact_mod_cast hj.le : (n:ℝ)≤((b^n:ℕ):ℝ))
      (by linarith : 0≤Real.exp e-1)
    have h₁₀ : ((x*y:ℕ):ℝ) < ((b^n:ℕ):ℝ)*Real.exp e := by
      have h₁₁ : ((x*y:ℕ):ℝ) ≤ ((b^n:ℕ):ℝ)+x := by exact_mod_cast h₃
      linarith only [h₈,h₉,h₁₁]
    have h₁₂ := Real.log_lt_log (by positivity) h₁₀
    rw [Real.log_mul (by positivity) (by positivity),Real.log_exp] at h₁₂
    exact h₁₂
  rw [L_mul hx hy,L_pow] at h₇
  have h₈ := mul_lt_mul_of_pos_right h₇ hc
  have h₉ : e*a' = L x*a' - (row b (s*x)-row b s) := div_mul_cancel₀ _ hc.ne'
  linarith only [h₄,h₅,h₆,h₈,h₉]

theorem Tail.scaling (h : Tail b s) (g : Good b s) (hx : 0<x)
    (hs : curve b s = L b*a') (hc : 0<a') : row b (s*x) = row b s + L x*a' := by
  have h₀ := h.upper g hx (by decide : 0<1) hs hc
  rw [one_mul,mul_one] at h₀
  linarith only [h₀,h.lower g hx hs hc]

theorem Q_pos (hb : 0<b) (hs : 0<s) : 0<Q b s := Nat.pos_of_mul_pos_right (b:=a s)
  (by rw [mul_Q];exact apos (Nat.mul_pos hb hs))

theorem row_log (hb : 0<b) (hs : 0<s) : row b s = L (Q b s) := by
  unfold row f
  rw [←mul_Q,L_mul (Q_pos hb hs) (apos hs),add_sub_cancel_right]

theorem Tail.integral (h : Tail b s) (g : Good b s) (hx : 0<x)
    (hs : curve b s = L b*a') (hc : 0<a') :
    (Q b (s*x) : ℝ) = Q b s * (x:ℝ)^a' := by
  have h₀ := h.scaling g hx hs hc
  have h₁ : 0<b := by have := h.pos;omega
  rw [row_log h₁ (Nat.mul_pos h.start hx),row_log h₁ h.start] at h₀
  have h₂ := congrArg Real.exp h₀
  unfold L at h₂
  rw [Real.exp_log (by exact_mod_cast Q_pos h₁ (Nat.mul_pos h.start hx)),Real.exp_add,
    Real.exp_log (by exact_mod_cast Q_pos h₁ h.start),←Real.rpow_def_of_pos (by positivity)] at h₂
  exact h₂

end Uniform.Grid
end SuperGrowth.Triple
#print axioms SuperGrowth.Triple.Uniform.Grid.Tail.integral
