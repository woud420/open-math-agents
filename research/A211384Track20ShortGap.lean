import A211384Track20BlockPrime

/-!
# A small half gap forces a large remainder in a two term geometric block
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
variable {G h L W Y D : ℕ}

theorem gap_identity (hH : 1<H) (hb : 2*Y≤B) (hy : 0<Y)
    (he : L*Y=G+1+h*((H-1)*B+Y)) (hl : L*B=G*(H+1)) :
    ∃ D, 0<D ∧ h*B*B+D=G*Y ∧
      D*(H-1)+2*G*Y=B*(G+1+h*Y) := by
  have h₀ : h*B*B*(H-1)+B*(G+1+h*Y)=G*Y*(H-1)+2*G*Y := by
    have h₁ : H-1+1=H := by omega
    have h₂ := congrArg (fun x => x*B) he
    have h₃ := congrArg (fun x => x*Y) hl
    have h₄ := congrArg (fun x => G*Y*x) h₁
    linarith only [h₂,h₃,h₄]
  have h₁ : h*B*B<G*Y := by
    by_contra! h₁
    have h₂ := Nat.mul_le_mul_right (H-1) h₁
    have h₃ := Nat.mul_le_mul_left G hb
    have h₄ : B*G<B*(G+1+h*Y) := Nat.mul_lt_mul_of_pos_left (by omega) (by omega)
    linarith only [h₀,h₂,h₃,h₄]
  obtain ⟨D,hD⟩ := Nat.exists_eq_add_of_le h₁.le
  refine ⟨D,by omega,hD.symm,?_⟩
  have h₂ := congrArg (·*(H-1)) hD
  linarith only [h₂,h₀]

theorem gap_residue (hH : 1<H) (hb : 2*Y≤B) (hy : 0<Y)
    (hB : 3≤B) (hh : 0<h) (hw : H=G*W)
    (he : L*Y=G+1+h*((H-1)*B+Y)) (hl : L*B=G*(H+1)) :
    ∃ D C, 0<D ∧ 0<C ∧ C<Y ∧ h*B*B+D=G*Y ∧
      B=D*W+Y+C ∧ G*C+B*(1+h*Y)=h*B*B := by
  obtain ⟨D,hD,h₁,h₂⟩ := gap_identity hH hb hy he hl
  have h₃ : G*(D*W+Y)+h*B*B=G*B+B*(1+h*Y) := by
    have h₄ := congrArg (fun x => D*x) (show H-1+1=G*W by omega)
    linarith only [h₄,h₁,h₂]
  have h₄ : h*Y+1<h*B := by
    have h₅ := Nat.mul_le_mul_left h (show Y+2≤B by omega)
    rw [mul_add] at h₅
    omega
  have h₅ : D*W+Y<B := by
    apply Nat.lt_of_mul_lt_mul_left (a:=G)
    have h₆ := Nat.mul_lt_mul_of_pos_left h₄ (by omega : 0<B)
    linarith only [h₃,h₆]
  obtain ⟨C,hC⟩ := Nat.exists_eq_add_of_le h₅.le
  have h₆ : G*C+B*(1+h*Y)=h*B*B := by
    have h₇ := congrArg (G*·) hC
    linarith only [h₃,h₇]
  refine ⟨D,C,hD,by omega,?_,h₁,hC,h₆⟩
  exact Nat.lt_of_mul_lt_mul_left (show G*C<G*Y by omega)

end A211384Track20
#print axioms A211384Track20.gap_identity
#print axioms A211384Track20.gap_residue
