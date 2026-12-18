import A211384Track21InteriorTwo
import A211384Track21Exclude
import A211384Track21GridSquare
import A211384Track21GcdWindow
import A211384Track21GcdOddNext

/-!
# A large first doubling loss and a simultaneous rise at half the gap
-/
namespace A211384Track20
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy
open A211384Global A211384Edge A211384Prong A211384GreedyTable.Fifth
open A211384GrowthTriple A211384Short A211384EvenTriple A211384Jump17 Finset
open A211384Dual18 A211384Edge18
set_option maxHeartbeats 22500000
set_option maxRecDepth 48000
variable {N n p q r d u v z m x y t k C H i B : ℕ}

open A211384Bit19
open A211384Reflect19
variable {l V s : ℕ}


open A211384Direct20

theorem aligned_square_far (h : Aligned n p q l V)
    (f : Aligned.Grid l (q-p) V B) (he : ¬Decrease (l*(l+1)*(q-p)))
    (hl : 2∣l) :
    5000001<p ∧ 5000000<l*(q-p) := by
  have hp := (aligned_bounds h).2.2
  obtain ⟨x,hx⟩ := hl
  have hl₀ := h.size
  have ht := h.grid_gap.1
  have hx₀ : 0<x := by omega
  have hm := (grid_two_falls f he ht hx.symm hx₀).1
  have h₁ := (Nat.le_mul_of_pos_left _ f.factor).trans hm
  have h₂ := h.cofactor.1
  rw [hx,mul_assoc] at h₁ h₂
  rw [hx,mul_assoc]
  by_contra! hh
  have hu : x*(q-p)≤2500000 := by omega
  exact (strict_two_twice (by omega) hu).not_ge h₁

theorem aligned_two_sided (h : Aligned n p q l V)
    (f : Aligned.Grid l (q-p) V B) (he : ¬Decrease (l*(l+1)*(q-p)))
    (hb : 1<B) (ht : q-p=2*d) :
    2500000<l*d ∧ B*mult 2 d≤ mult 2 (l*d) ∧
      B*mult 2 (2*(l*d)) ≤ mult 2 (l*d) ∧
      B*mult 2 ((l+1)*(l*d)) ≤ mult 2 (l*d) := by
  have hl : 2∣l := by by_contra hh;have := aligned_odd_one h he f hh;omega
  have hd : 1<d := by
    by_contra! hh
    have he₀ := h.grid_gap.1
    have hp := (aligned_square_far h f he hl).2
    have hj := aligned_odd_jump h f he hb (by
      rw [ht] at hp
      rw [ht]
      have := Nat.mul_le_mul_left l (show 2*d≤2 by omega)
      omega)
    dsimp at hj
    omega
  have hx := (aligned_square_far h f he hl).2
  rw [ht,mul_left_comm] at hx
  have hs := aligned_subrow_cap h he hl hd (by decide : 1<2) ht
  have hh := factor_identity l 2 (show 0<d by omega)
  rw [←ht,f.left] at hh
  have hr := hh.symm.trans_le (Nat.mul_le_mul_right (mult 2 (l*d)) hs)
  obtain ⟨x,hx'⟩ := hl
  have := h.size
  have hf := grid_two_falls f he h.grid_gap.1 hx'.symm (by omega)
  rw [ht,←mul_assoc x,mul_comm x 2,←hx',mul_left_comm l 2] at hf
  refine ⟨by omega,?_,hf⟩
  have hv : 0<V := (h.size.trans (mult_lower (show 0<d by omega) l)).trans hs
  rw [mul_comm (mult 2 d),mul_assoc V] at hr
  exact Nat.le_of_mul_le_mul_left hr hv

end A211384Track20
#print axioms A211384Track20.aligned_square_far
#print axioms A211384Track20.aligned_two_sided
