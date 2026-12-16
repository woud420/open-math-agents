import A211384SuperTripleInteriorFalls

/-!
# Arbitrary prime multipliers in the same interval of quotient falls
-/
namespace SuperGrowth.Triple
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 Filter
set_option maxHeartbeats 3500000
set_option maxRecDepth 24000

variable {p q r x y z d N G C l B t : ℕ}

namespace Interior

variable {n m u v w i j k K b c : ℕ}

def Block (n x y C K : ℕ) : Prop :=
  ∃ i j, ((i=10 ∧ j=17) ∨ (i=16 ∧ j=29)) ∧
    ∃ f : Fin K ↪ ℕ, ∀ u, (f u).Prime ∧ y ≤ 2*f u ∧ f u ≤ 2*y ∧ Band n x (f u) C i j

theorem bands (C : ℕ) (hk : 0<K) :
    ∃ T : ℕ, 100 ≤ T ∧ ∀ n x y : ℕ, T≤x → T≤y → 0<n → n≤x*y →
      100*(x*y) ≤ 101*n → Q 2 n=2 → Block n x y C K := by
  obtain ⟨L,hL⟩ := eventually_atTop.mp
    (above_two ((2*C)^2) 5 2 (by decide) (by decide))
  obtain ⟨U,hU⟩ := eventually_atTop.mp (Uniform.block (by decide : 0<2100) hk)
  obtain ⟨V,hV⟩ := eventually_atTop.mp (Uniform.block (by decide : 0<1280) hk)
  refine ⟨100+L+U+V,by omega,?_⟩
  intro n x y hx hy hn hl hu hv
  by_cases hh : 2*C*a (11*x/10) < a (17*x/10)
  · obtain ⟨f,hf⟩ := hU y (by omega)
    refine ⟨10,17,.inl ⟨rfl,rfl⟩,f,fun u => ?_⟩
    obtain ⟨hp,_,h₁,h₂⟩ := hf u
    exact ⟨hp,by omega,by omega,first_band hv hn (by omega) hl hu h₁ h₂ hh⟩
  have h := hL (11*x/10) (by omega) (29*x/10) (by omega)
  rw [sq,mul_assoc] at h
  have hh' := (Nat.mul_le_mul_left _ (le_of_not_gt hh)).trans_lt h
  obtain ⟨f,hf⟩ := hV y (by omega)
  refine ⟨16,29,.inr ⟨rfl,rfl⟩,f,fun u => ?_⟩
  obtain ⟨hp,_,h₁,h₂⟩ := hf u
  exact ⟨hp,by omega,by omega,second_band hv hn (by omega) hl hu h₁ h₂ hh'⟩

theorem all_scales (C : ℕ) (hk : 0<K) :
    ∃ T : ℕ, 100 ≤ T ∧ ∀ n x : ℕ, T≤x → T*x≤n → Q 2 n=2 →
      Block n x (n/x+1) C K := by
  obtain ⟨T,hT,h⟩ := bands C hk
  refine ⟨T,hT,fun n x hx hn hv => ?_⟩
  have hx₀ : 0<x := by omega
  have ht : 100*x ≤ n := (Nat.mul_le_mul_right _ hT).trans hn
  have hy := (Nat.le_div_iff_mul_le hx₀).mpr hn
  have hu := Nat.mul_div_le n x
  exact h n x _ hx (by omega) (by omega) (Nat.lt_mul_div_succ _ hx₀).le
    (by rw [mul_add,mul_one]; omega) hv

end Interior

end SuperGrowth.Triple
#print axioms SuperGrowth.Triple.Interior.bands
#print axioms SuperGrowth.Triple.Interior.all_scales
