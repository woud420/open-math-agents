import A211384SuperTripleInteriorOutside

/-!
# The simultaneous step can avoid every prime power
-/
namespace SuperGrowth.Triple
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 Filter
set_option maxHeartbeats 3500000
set_option maxRecDepth 24000

variable {p q r x y z d N G C l B t : ℕ}

namespace Interior

variable {n m u v w i j k K b c : ℕ}

open Finset Uniform.Grid

variable {P : ℕ → Prop} {g : ℕ → ℝ} {H : ℝ}

theorem general (hpos : ∀ d, 1<d → 0≤g d)
    (hcap : ∀ d, 1<d → P d → f d - f (d-1) ≤ g d)
    (hb : ∀ b c : ℕ, 2≤b → c≤2*b → ∑ d ∈ Ioc b c, g d ≤ H) (hk : 0<K) :
    ∃ T : ℕ, 100 ≤ T ∧ ∀ n x y : ℕ, T≤x → 0<n → n≤x*y →
      100*(x*y) ≤ 101*n → Q 2 n=2 →
      Outside P n x y 2100 K ∨ Outside P n x y 1280 K := by
  let R : ℝ := 2*(K:ℝ)*L 2 + 2*(↑(3*K):ℝ) + H
  obtain ⟨A,hA⟩ := eventually_atTop.mp (span (2*R))
  obtain ⟨U,hU⟩ := eventually_atTop.mp (superpolynomial 3)
  refine ⟨100+A+U+6*K,by omega,?_⟩
  intro n x y hx hn hl hu hv
  have hs : ∀ t, x≤t → t^3 < a t := fun t ht => hU t (by omega)
  by_cases hh : R < f (17*x/10) - f (11*x/10)
  · left
    apply outside_of hpos hcap (hb (11*x/10) (17*x/10) (by omega) (by omega)) hv hn hk (by omega) hs (by omega) (by omega) (by omega) hh
    intro p hp hp'
    have h₁ := Nat.mul_le_mul hp (show 10*x ≤ 10*(11*x/10) by omega)
    have h₂ := Nat.mul_le_mul hp' (show 10*(17*x/10) ≤ 18*x by omega)
    constructor <;> nlinarith only [h₁,h₂,hn,hl,hu]
  have hh' : R < f (29*x/10) - f (17*x/10) := by linarith only [hh,hA x (by omega)]
  right
  apply outside_of hpos hcap (hb (17*x/10) (29*x/10) (by omega) (by omega)) hv hn hk (by omega) hs (by omega) (by omega) (by omega) hh'
  intro p hp hp'
  have h₁ := Nat.mul_le_mul hp (show 16*x ≤ 10*(17*x/10) by omega)
  have h₂ := Nat.mul_le_mul hp' (show 10*(29*x/10) ≤ 30*x by omega)
  constructor <;> nlinarith only [h₁,h₂,hn,hl,hu]

theorem nonsingle (hk : 0<K) :
    ∃ T : ℕ, 100 ≤ T ∧ ∀ n x : ℕ, T≤x → 100*x≤n → Q 2 n=2 →
      Outside IsPrimePow n x (n/x+1) 2100 K ∨ Outside IsPrimePow n x (n/x+1) 1280 K := by
  obtain ⟨B,_,hb⟩ := bounded
  have hg : ∀ d, 1<d → IsPrimePow d → f d - f (d-1) ≤ charge d := by
    intro d _ hd
    simp [charge,hd]
  obtain ⟨T,hT,h⟩ := general (fun _ hd => charge_nonneg hd) hg hb hk
  refine ⟨T,hT,fun n x hx hn hv => ?_⟩
  have hx₀ : 0<x := by omega
  have hu := Nat.mul_div_le n x
  exact h n x _ hx (by omega) (Nat.lt_mul_div_succ _ hx₀).le
    (by rw [mul_add,mul_one]; omega) hv

end Interior

end SuperGrowth.Triple
#print axioms SuperGrowth.Triple.Interior.general
#print axioms SuperGrowth.Triple.Interior.nonsingle
