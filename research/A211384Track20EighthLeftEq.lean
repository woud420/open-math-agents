import A211384Track20EighthRight

/-!
# A second positive quotient when S divides U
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

theorem divided (hu : U=S*V) (hq : 1+c^2*m=S*q) :
    (q:ℤ)-2*m+c^2*V+σ*A*V*c=S*(σ*A*V*c*(m-V*c^2)-m^2) := by
  have h₀ := a.he
  unfold eighthEq at h₀
  rw [hu] at h₀
  have h₁ := congrArg (fun i : ℕ => (i:ℤ)) hq
  push_cast at h₀ h₁
  apply mul_left_cancel₀ (show (S:ℤ)≠0 by exact_mod_cast a.size.2.1.ne')
  linear_combination h₀ - h₁

theorem third (hu : U=S*V) (hq : 1+c^2*m=S*q) (hv : V^2∣S) :
    ∃ t : ℕ, q*c^2+2=V*t ∧
      ((V:ℤ)∣(t:ℤ)+c^4+σ*A*c^3) := by
  have h₀ := a.divided hu hq
  have h₁ := congrArg (fun x : ℕ => (x:ℤ)) hq
  push_cast at h₁
  obtain ⟨u,hu'⟩ := hv
  have h₂ := congrArg (fun x : ℕ => (x:ℤ)) hu'
  push_cast at h₂
  let z := (σ*A*V*c*(m-V*c^2)-m^2)*c^2+2*q
  have h₃ : (q:ℤ)*c^2+2+(V:ℤ)*(c^4+σ*A*c^3)=S*z := by
    unfold z
    linear_combination c^2*h₀+2*h₁
  rw [h₂] at h₃
  have h₄ : V∣q*c^2+2 := by
    have h₅ : (V:ℤ)∣(q:ℤ)*c^2+2 :=
      ⟨V*u*z-(c^4+σ*A*c^3),by linarith only [h₃]⟩
    exact_mod_cast h₅
  obtain ⟨t,ht⟩ := h₄
  refine ⟨t,ht,(u:ℤ)*z,?_⟩
  have hv' := Nat.pos_of_mul_pos_left (show 0<S*V by rw [←hu];exact a.size.1)
  have h₅ := congrArg (fun x : ℕ => (x:ℤ)) ht
  push_cast at h₅
  apply mul_left_cancel₀ (show (V:ℤ)≠0 by exact_mod_cast hv'.ne')
  linarith only [h₃,h₅]

end Eighth

end A211384Track20
#print axioms A211384Track20.Eighth.divided
#print axioms A211384Track20.Eighth.third
