import A211384Track20ShortImprove

/-!
# A positive congruence for half gaps at or above the quotient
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
variable {G h L Y F W T : ℕ}

theorem upper_residue (hH : 1<H) (hB : 0<B) (hw : H=G*W) (ht : Y=B+T)
    (he : L*Y=G+1+h*((H-1)*B+Y)) (hl : L*B=G*(H+1)) :
    ∃ F C, 0<F ∧ 0<C ∧ h*B*B+F=G*Y ∧ C=F*W+T ∧ G*C=B*(1+h*T) := by
  obtain ⟨D,hD,h₁,_⟩ := full_remainder hH hB rfl he hl
  have h₂ : G*(D*W+Y)+h*B*B=G*B+B*(1+h*Y) := by
    have h₄ := congrArg (fun x => D*x) hw
    have h₅ := congrArg (fun x => x*B) he
    have h₆ := congrArg (fun x => x*Y) hl
    have h₇ := congrArg (fun x => x*(H-1)) h₁
    have h₈ := congrArg (fun x => x*(G*Y)) (Nat.sub_add_cancel (by omega : 1≤H))
    have h₉ := congrArg (fun x => x*D) (Nat.sub_add_cancel (by omega : 1≤H))
    linarith only [h₁,h₄,h₅,h₆,h₇,h₈,h₉]
  have h₃ : 0<W := Nat.pos_of_mul_pos_left (by omega : 0<G*W)
  rw [ht] at h₂
  exact ⟨D,D*W+T,hD,by positivity,h₁,rfl,by linarith only [h₂]⟩

theorem upper_bounds (hB : 0<B) (hh : 0<h) (hF : 0<F) (hG : 0<G)
    (ht : Y=B+T) (hu : Y≤r*B)
    (h₁ : h*B*B+F=G*Y) (h₂ : C=F*W+T) (h₃ : G*C=B*(1+h*T)) :
    C≤r^2*B ∧ h*F*W<r^3*G := by
  have h₄ : h*B<r*G := Nat.lt_of_mul_lt_mul_right (a:=B)
    (by have h₅ := Nat.mul_le_mul_left G hu;linarith only [h₁,h₅,hF])
  have h₅ : 1+h*T<h*Y+1 := by
    rw [ht,mul_add]
    have := Nat.mul_pos hh hB
    omega
  have h₆ : h*Y<r^2*G := by
    have h₇ := Nat.mul_le_mul_left h hu
    have hr : 0<r := Nat.pos_of_mul_pos_right (by omega : 0<r*B)
    have h₈ := Nat.mul_lt_mul_of_pos_left h₄ hr
    linarith only [h₇,h₈]
  have h₇ : C≤r^2*B := Nat.le_of_mul_le_mul_left (c:=G)
    (by rw [h₃,show G*(r^2*B)=B*(r^2*G) by ring];exact Nat.mul_le_mul_left _ (by omega)) hG
  have hr : 0<r := Nat.pos_of_mul_pos_right (by omega : 0<r*B)
  have h₈ := Nat.mul_lt_mul_of_pos_left h₄ (pow_pos hr 2)
  have h₉ := Nat.mul_le_mul_left h h₇
  have h₁₀ := Nat.mul_le_mul_left h (show F*W≤C by omega)
  exact ⟨h₇,by linarith only [h₈,h₉,h₁₀]⟩

end A211384Track20
#print axioms A211384Track20.upper_residue
#print axioms A211384Track20.upper_bounds
