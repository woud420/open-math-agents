import A211384Track20ShortSide

/-!
# The remainder consumes less than a quarter of the prime power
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
variable {G h W Y D : ℕ}

theorem side_quarter (hD : 0<D) (hC : 0<C) (hh : 0<h)
    (h₁ : h*B*B+D=G*Y)
    (h₂ : B=D*W+Y+C) (h₃ : G*C+B*(1+h*Y)=h*B*B) :
    4*C<B ∧ 4*(h*D)*W<G := by
  have h₀ : Y<B := by omega
  have hg : 0<G := Nat.pos_of_mul_pos_right (show 0<G*Y by omega)
  have h₄ := Nat.mul_lt_mul_of_pos_right (by omega : h*B*B<G*Y)
    (Nat.sub_pos_of_lt h₀)
  have h₅ := congrArg (fun t => h*B*B*t) (Nat.add_sub_of_le h₀.le)
  have h₆ := congrArg (fun t => G*Y*t) (Nat.add_sub_of_le h₀.le)
  have h₇ := congrArg (fun t => t*B) h₃
  have h₈ := Nat.mul_le_mul_left G (show 4*Y*B≤B^2+4*Y^2 by
    zify
    nlinarith [sq_nonneg ((B:ℤ)-2*Y)])
  have h₉ : 4*C<B := Nat.lt_of_mul_lt_mul_left (a:=G*B)
    (show G*B*(4*C)<G*B*B by linarith only [h₄,h₅,h₆,h₇,h₈,Nat.zero_le (B^2)])
  have h₁₀ := Nat.mul_le_mul_left B (show 1≤h*C by exact Nat.mul_pos hh hC)
  have h₁₁ := congrArg (fun t => h*B*t) h₂
  have h₁₂ := Nat.mul_lt_mul_of_pos_left h₉ hg
  exact ⟨h₉,Nat.lt_of_mul_lt_mul_left
    (show B*(4*(h*D)*W)<B*G by linarith only [h₁₀,h₁₁,h₁₂,h₃])⟩

end A211384Track20
#print axioms A211384Track20.side_quarter
