import A211384Track20ShortModuli
import A211384Track20FirstProduct

/-!
# A positive remainder for every half gap at a two-block predecessor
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
variable {G h L Y D : ℕ}

theorem full_remainder (hH : 1<H) (hB : 0<B) (hx : x=(H-1)*B+Y)
    (he : L*Y=G+1+h*x) (hl : L*B=G*(H+1)) :
    ∃ F, 0<F ∧ h*B*B+F=G*Y ∧ F*x=B^2+G*(Nat.dist B Y)^2 := by
  have h₀ : x+B=H*B+Y := by
    have h₁ := congrArg (fun t => t*B) (Nat.sub_add_cancel (by omega : 1≤H))
    rw [add_mul,one_mul] at h₁
    omega
  have h₁ : (Nat.dist B Y)^2+2*B*Y=B^2+Y^2 := by
    rcases le_total B Y with h|h
    · rw [Nat.dist_eq_sub_of_le h]
      have ht := Nat.add_sub_of_le h
      have ht' := congrArg (fun t => t^2) ht
      have hu := congrArg (fun t => t*B) ht
      linarith only [ht',hu]
    rw [Nat.dist_eq_sub_of_le_right h]
    have ht := Nat.add_sub_of_le h
    have ht' := congrArg (fun t => t^2) ht
    have hu := congrArg (fun t => t*Y) ht
    linarith only [ht',hu]
  have h₂ : h*B*B*x+(B^2+G*(Nat.dist B Y)^2)=G*Y*x := by
    have h₃ := congrArg (fun t => t*B*B) he
    have h₄ := congrArg (fun t => t*Y*B) hl
    have h₅ := congrArg (fun t => t*G*Y) h₀
    have h₆ := congrArg (fun t => t*G) h₁
    linarith only [h₃,h₄,h₅,h₆]
  have h₇ : h*B*B<G*Y := Nat.lt_of_mul_lt_mul_right
    (show h*B*B*x<G*Y*x by have : 0<B^2 := pow_pos hB _;omega)
  obtain ⟨F,hF⟩ := Nat.exists_eq_add_of_le h₇.le
  refine ⟨F,by omega,hF.symm,?_⟩
  rw [hF,add_mul] at h₂
  omega

end A211384Track20
#print axioms A211384Track20.full_remainder
