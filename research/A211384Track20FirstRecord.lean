import A211384Track20FirstUniversal

/-!
# All earlier quotient arguments below a common bound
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
def fitCost (k : ℕ) : ℕ := if 2∣k then 2 else 1

theorem First.record (h : First p q z) (hk : 0<k) (hx : 1<x)
    (hf : k*(q*z+fitCost k*x)≤p*q*z) :
    mult k x< mult p (q*z) := by
  have hz := h.hz
  have hx' : 0<x := by omega
  by_cases ho : 2∣k
  · simp only [fitCost,if_pos ho] at hf
    obtain ⟨y,hy,hy',hb,ha⟩ := odd_round hx' (q*z)
    exact h.later hx hk hy (.inr hy') (by rw [mul_assoc];exact
      (Nat.mul_lt_mul_of_pos_left ha hk).trans_le hf) hb
  simp only [fitCost,if_neg ho,one_mul] at hf
  let y := (q*z-1)/x+1
  have hy : q*z≤y*x ∧ y*x<q*z+x := by
    have h₁ := Nat.div_add_mod (q*z-1) x
    have h₂ := Nat.mod_lt (q*z-1) hx'
    have h₃ := Nat.mul_pos h.hq.pos (show 0<z by omega)
    rw [show y*x=x*((q*z-1)/x)+x by unfold y;ring]
    omega
  exact h.later hx hk (Nat.succ_pos _) (.inl ho) (by
    rw [mul_assoc];exact (Nat.mul_lt_mul_of_pos_left hy.2 hk).trans_le hf) hy.1

theorem First.records (h : First p q z) (hp : 3≤p) (hx : 1<x)
    (hs : (p-2)*x≤2*q*z) : mult (p-2) x< mult p (q*z) := by
  have ho : ¬2∣p-2 := by have := h.hp.eq_two_or_odd;omega
  apply h.record (by omega) hx
  rw [fitCost,if_neg ho,one_mul,mul_add,Nat.sub_mul,mul_assoc p q]
  rw [mul_assoc 2 q] at hs
  have := Nat.mul_le_mul_right (q*z) (show 2≤p by omega)
  omega

end A211384Track20
#print axioms A211384Track20.First.record
#print axioms A211384Track20.First.records
