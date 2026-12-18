import A211384Track20ShortIdentity

/-!
# Positive residues whenever the increase is below the preceding quotient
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

theorem side_residue (hH : 1<H) (hb : Y<B) (hh : 0<h) (hw : H=G*W) (hw' : 2≤W)
    (he : L*Y=G+1+h*((H-1)*B+Y)) (hl : L*B=G*(H+1)) :
    ∃ D C, 0<D ∧ 0<C ∧ C<Y ∧ h*B*B+D=G*Y ∧
      B=D*W+Y+C ∧ G*C+B*(1+h*Y)=h*B*B := by
  obtain ⟨D,hD,h₁,_⟩ := full_remainder hH (by omega) rfl he hl
  have h₃ : G*(D*W+Y)+h*B*B=G*B+B*(1+h*Y) := by
    have h₄ := congrArg (fun x => D*x) hw
    have h₅ := congrArg (fun x => x*B) he
    have h₆ := congrArg (fun x => x*Y) hl
    have h₇ := congrArg (fun x => x*(H-1)) h₁
    have h₈ := congrArg (fun x => x*(G*Y)) (Nat.sub_add_cancel (by omega : 1≤H))
    have h₉ := congrArg (fun x => x*D) (Nat.sub_add_cancel (by omega : 1≤H))
    linarith only [h₁,h₄,h₅,h₆,h₇,h₈,h₉]
  have h₄ : h*Y+1≤h*B := Nat.mul_lt_mul_of_pos_left hb hh
  have h₅ : D*W+Y<B := by
    have h₆ := Nat.mul_le_mul_left B h₄
    have h₇ : D*W+Y≤B := Nat.le_of_mul_le_mul_left
      (show G*(D*W+Y)≤G*B by linarith only [h₃,h₆]) (Nat.pos_of_mul_pos_right (show 0<G*W by omega))
    by_contra! h'
    have ht := Nat.mul_le_mul (show 1≤D from hD) hw'
    rw [one_mul] at ht
    have hh' := Nat.mul_le_mul_left h (show Y+2≤B by omega)
    rw [mul_add] at hh'
    have hu := Nat.mul_lt_mul_of_pos_left (by omega : 1+h*Y<h*B) (by omega : 0<B)
    rw [le_antisymm h₇ h'] at h₃
    linarith only [hu,h₃]
  obtain ⟨C,hC⟩ := Nat.exists_eq_add_of_le h₅.le
  have h₆ : G*C+B*(1+h*Y)=h*B*B := by
    have h₇ := congrArg (G*·) hC
    linarith only [h₃,h₇]
  refine ⟨D,C,hD,by omega,?_,h₁,hC,h₆⟩
  exact Nat.lt_of_mul_lt_mul_left (show G*C<G*Y by omega)

end A211384Track20
#print axioms A211384Track20.side_residue
