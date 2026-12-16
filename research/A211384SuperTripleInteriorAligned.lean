import A211384SuperTripleInteriorMulti

/-!
# A common step on prescribed multiples of any factor
-/
namespace SuperGrowth.Triple
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 Filter
set_option maxHeartbeats 3500000
set_option maxRecDepth 24000

variable {p q r x y z d N G C l B t : ℕ}

namespace Interior

variable {n m u v w i j k K b c : ℕ}

open Finset Uniform.Grid

theorem specified (hk : 0<K) :
    ∃ T : ℕ, 100 ≤ T ∧ ∀ n x y : ℕ, T≤x → 0<n → n≤x*y →
      100*(x*y) ≤ 101*n → Q 2 n=2 →
      Outside IsPrimePow n x y 2100 K ∨ Outside IsPrimePow n x y 1280 K := by
  obtain ⟨B,_,hb⟩ := bounded
  have hg : ∀ d, 1<d → IsPrimePow d → f d - f (d-1) ≤ charge d := by
    intro d _ hd
    simp [charge,hd]
  exact general (fun _ hd => charge_nonneg hd) hg hb hk

def Progression (n p d i K : ℕ) : Prop :=
  ∀ j : ℕ, j<K →
    let s := (i*K+j)*p
    n<s*(d-1) ∧ s*d<2*n ∧ Q s d < Q s (d-1) ∧
      Q s d^2*a d < Q s (d-1)^2*a (d-1)

theorem prescribed (hk : 0<K)
    (h : Outside IsPrimePow n x (2000*K*p) i K) :
    ∃ d, x<d ∧ d≤3*x ∧ d^2<a d-a (d-1) ∧ ¬IsPrimePow d ∧
      K*a d < d*(a d-a (d-1)) ∧ a (d-1)/M d+1 ≤ d/K ∧ Progression n p d i K := by
  let s := (range K).image fun j => (i*K+j)*p
  have hc : 0<s.card := card_pos.mpr ⟨(i*K+0)*p, mem_image.mpr ⟨0,mem_range.mpr hk,rfl⟩⟩
  have h₀ : s.card ≤ K := card_image_le.trans (card_range _).le
  have hw : ∀ u ∈ s, i*(2000*K*p) ≤ 2000*u ∧ 2000*u ≤ (i+1)*(2000*K*p) := by
    intro u hu
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hu
    have := mem_range.mp hj
    constructor <;> nlinarith only [Nat.mul_le_mul_right p this.le,Nat.zero_le (j*p)]
  obtain ⟨d,hd,hu,h₁,h₂,h₃,h₄,e,_,he,h₅⟩ := h s hc hw
  refine ⟨d,hd,hu,h₁,h₂,h₃,by omega,fun j hj => h₅ _ (mem_image.mpr
    ⟨j,mem_range.mpr hj,rfl⟩) ?_⟩
  intro hx
  exact he.not_ge (h₀.trans (Nat.le_mul_of_pos_right _ (card_pos.mpr ⟨_,hx⟩)))

end Interior

end SuperGrowth.Triple
#print axioms SuperGrowth.Triple.Interior.specified
#print axioms SuperGrowth.Triple.Interior.prescribed
