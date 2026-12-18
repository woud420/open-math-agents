import A211384Track20EighthLeftEq

/-!
# A final residue by eliminating c modulo V
-/
namespace A211384Track20
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy
open A211384Global A211384Edge A211384Prong A211384GreedyTable.Fifth
open A211384GrowthTriple A211384Short A211384EvenTriple A211384Jump17 Finset
open A211384Dual18 A211384Edge18
set_option maxHeartbeats 25000000
set_option maxRecDepth 48000
variable {N n p q r d u v z m x y t k C H i B : ℕ}

open A211384Bit19
variable {G h W Y F A b c f U S V X : ℕ}
variable {R : ℕ} {σ : ℤ}

namespace Eighth
variable (a : Eighth A U S W G c m R σ)
include a

theorem fourth (ht : q*c^2+2=V*t)
    (hx : (V:ℤ)∣(t:ℤ)+c^4+σ*A*c^3) (ha : V=A*X) :
    ∃ y : ℕ, q^2*t+4=A*y ∧ X∣y^2+8*q := by
  obtain ⟨z,hz⟩ := hx
  have h₀ := congrArg (fun i : ℕ => (i:ℤ)) ht
  have h₁ := congrArg (fun i : ℕ => (i:ℤ)) ha
  push_cast at h₀ h₁
  let b := (q:ℤ)^2*z-t*(q*c^2-2+σ*A*c*q)
  have h₂ : (q:ℤ)^2*t+4-σ*A*2*c*q=V*b := by
    unfold b
    linear_combination q^2*hz-(q*c^2-2+σ*A*c*q)*h₀
  rw [h₁] at h₂
  have h₃ : A∣q^2*t+4 := by
    have h₄ : (A:ℤ)∣(q:ℤ)^2*t+4 :=
      ⟨X*b+σ*2*c*q,by linarith only [h₂]⟩
    exact_mod_cast h₄
  obtain ⟨y,hy⟩ := h₃
  refine ⟨y,hy,?_⟩
  have h₄ := congrArg (fun i : ℕ => (i:ℤ)) hy
  push_cast at h₄
  have h₅ : (y:ℤ)-σ*2*c*q=X*b := by
    apply mul_left_cancel₀ (show (A:ℤ)≠0 by have := a.ha;omega)
    linarith only [h₂,h₄]
  rw [h₁] at h₀
  have h₆ : (X:ℤ)∣(y:ℤ)^2+8*q := by
    refine ⟨b*(y+σ*2*c*q)+4*q*A*t,?_⟩
    linear_combination (y+σ*2*c*q)*h₅ + 4*q*h₀ + 4*c^2*q^2*a.hσ
  exact_mod_cast h₆

end Eighth

end A211384Track20
#print axioms A211384Track20.Eighth.fourth
