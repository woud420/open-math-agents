import A211384Track21RatioCut
import A211384Track20FirstBoth

/-!
# The exact loss ratio on the right of the first decrease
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


theorem First.right_exact (h : First p q z) (hx : 1<x) (hi : 0< i) (hy : 0<y)
    (ho : ¬2∣i ∨ ¬2∣y) (hu : i*y*x<p*q*z)
    (ha : p*z≤ i*x) (hb : q*z≤y*x) :
    factorG p q z*a z<upperG p q z*a x := by
  have hz := h.hz
  have h₁ := (h.right hx hi hy ho hu ha hb).1
  have h₂ := upperG_eq h.hp.pos h.hq.pos (show 0<z by omega)
  rw [mult_eq (p*q) z,pairBase_eq,←mul_assoc] at h₂
  have h₃ := Nat.eq_of_mul_eq_mul_right (pos _ (show 0<z by omega)) h₂
  have h₄ : rowProd p q z=factorG p q z*factorL p q z :=
    (Nat.gcd_mul_lcm ..).symm
  rw [←h₃,h₄,mul_right_comm (factorG ..),mul_right_comm (upperG ..)] at h₁
  exact Nat.lt_of_mul_lt_mul_right h₁

theorem First.right_next (h : First p q z) (hp : 2*(z+1)≤p) (hq : z+1≤q) :
    factorG p q z*a z<upperG p q z*a (z+1) := by
  have hz := h.hz
  obtain ⟨i,y,hi,hy,ho,ha,hb,hu⟩ := fit_adjacent (by omega) hp hq rfl
  exact h.right_exact (by omega) hi hy (.inl (ho (by have := h.hp.eq_two_or_odd; omega)))
    hu ha hb

theorem First.right_jump (h : First p q z) (hp : 2*(z+1)≤p) (hq : z+1≤q)
    (hr : 2*upperG p q z≤factorG p q z) :
    2*a z<a (z+1) ∧ a (z+1)=M (z+1) := by
  have hz := h.hz
  have h₁ := (Nat.mul_le_mul_right (a z) hr).trans_lt (h.right_next hp hq)
  rw [mul_comm 2,mul_assoc] at h₁
  have h₂ := Nat.lt_of_mul_lt_mul_left h₁
  have hg := greedy (z+1) (by omega)
  rw [Nat.add_sub_cancel] at hg
  exact ⟨h₂,(A211384Prong.low_multiplier (by omega : 3≤z+1)
    (by rw [Nat.add_sub_cancel];omega)).resolve_right (by omega)⟩

theorem First.right_even (h : First p q z) (hp : 2*(z+1)≤p) (hq : z+1≤q)
    (hr : 2*upperG p q z≤factorG p q z) (he : 2∣z) :
    5000000<z+1 ∧ a (z+1)=M (z+1) ∧
    (∀ r k : ℕ, r.Prime → z+1≠r^k) ∧
    (∀ r s : ℕ, r.Prime → s.Prime → z+1≠r*s) := by
  have hz := h.hz
  have hu := (Nat.le_mul_of_pos_right p h.hq.pos).trans
    (Nat.le_mul_of_pos_right _ (show 0<z by omega))
  exact odd_jump_price h.prior (by omega : z+1<p*q*z) (by omega) (by omega)
    (by rw [Nat.add_sub_cancel];exact (h.right_jump hp hq hr).1)

end A211384Track20
#print axioms A211384Track20.First.right_exact
#print axioms A211384Track20.First.right_next
#print axioms A211384Track20.First.right_jump
#print axioms A211384Track20.First.right_even
