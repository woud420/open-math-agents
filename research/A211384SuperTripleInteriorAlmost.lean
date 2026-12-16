import A211384SuperTripleInteriorDense

/-!
# Uniform simultaneous quotient falls at every intermediate scale
-/
namespace SuperGrowth.Triple
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 Filter
set_option maxHeartbeats 3500000
set_option maxRecDepth 24000

variable {p q r x y z d N G C l B t : ℕ}

namespace Interior

variable {n m u v w i j k K b c : ℕ}

open Finset Uniform.Grid

theorem span (R : ℝ) :
    ∀ᶠ x : ℕ in atTop, R < f (29*x/10)-f (11*x/10) := by
  obtain ⟨C,hC⟩ := exists_nat_gt (Real.exp R)
  have hc : (0:ℝ)<C := (Real.exp_pos R).trans hC
  have hc' : 0<C := by exact_mod_cast hc
  obtain ⟨L₀,hL⟩ := eventually_atTop.mp (above_two C 5 2 (by decide) (by decide))
  filter_upwards [eventually_ge_atTop (100+L₀)] with x hx
  have h := hL (11*x/10) (by omega) (29*x/10) (by omega)
  have hh := apos (show 0<11*x/10 by omega)
  have hl := L_mono (Nat.mul_pos hc' hh) h.le
  rw [Uniform.Grid.L_mul hc' hh] at hl
  have h₁ : R < L C := by simpa [L] using Real.log_lt_log (Real.exp_pos R) hC
  unfold f
  linarith only [hl,h₁]

theorem almost (hk : 0<K) :
    ∃ T : ℕ, 100 ≤ T ∧ ∀ n x y : ℕ, T≤x → 0<n → n≤x*y →
      100*(x*y) ≤ 101*n → Q 2 n=2 →
      Most n x y 2100 K ∨ Most n x y 1280 K := by
  let R : ℝ := 2*(K:ℝ)*L 2 + 2*(↑(3*K):ℝ)
  obtain ⟨A,hA⟩ := eventually_atTop.mp (span (2*R))
  obtain ⟨U,hU⟩ := eventually_atTop.mp (superpolynomial 3)
  refine ⟨100+A+U+6*K,by omega,?_⟩
  intro n x y hx hn hl hu hv
  have hs : ∀ t, x≤t → t^3 < a t := fun t ht => hU t (by omega)
  by_cases hh : R < f (17*x/10) - f (11*x/10)
  · left
    apply dense_of hv hn hk (by omega) hs (by omega) (by omega) (by omega) hh
    intro p hp hp'
    have h₁ := Nat.mul_le_mul hp (show 10*x ≤ 10*(11*x/10) by omega)
    have h₂ := Nat.mul_le_mul hp' (show 10*(17*x/10) ≤ 18*x by omega)
    constructor <;> nlinarith only [h₁,h₂,hn,hl,hu]
  have hh' : R < f (29*x/10) - f (17*x/10) := by linarith only [hh,hA x (by omega)]
  right
  apply dense_of hv hn hk (by omega) hs (by omega) (by omega) (by omega) hh'
  intro p hp hp'
  have h₁ := Nat.mul_le_mul hp (show 16*x ≤ 10*(17*x/10) by omega)
  have h₂ := Nat.mul_le_mul hp' (show 10*(29*x/10) ≤ 30*x by omega)
  constructor <;> nlinarith only [h₁,h₂,hn,hl,hu]

theorem dense (hk : 0<K) :
    ∃ T : ℕ, 100 ≤ T ∧ ∀ n x : ℕ, T≤x → 100*x≤n → Q 2 n=2 →
      Most n x (n/x+1) 2100 K ∨ Most n x (n/x+1) 1280 K := by
  obtain ⟨T,hT,h⟩ := almost hk
  refine ⟨T,hT,fun n x hx hn hv => ?_⟩
  have hx₀ : 0<x := by omega
  have hu := Nat.mul_div_le n x
  exact h n x _ hx (by omega) (Nat.lt_mul_div_succ _ hx₀).le
    (by rw [mul_add,mul_one]; omega) hv

end Interior

end SuperGrowth.Triple
#print axioms SuperGrowth.Triple.Interior.span
#print axioms SuperGrowth.Triple.Interior.almost
#print axioms SuperGrowth.Triple.Interior.dense
