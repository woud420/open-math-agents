import A211384Track20FirstOther

/-!
# Descent by the actual size of a prime decrease without a multiplier hypothesis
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
theorem First.asymmetric (h : First p q z) (hz : 26≤z) (hc : ¬z.Prime)
    (hs : block p z (z-1)≤lost p q z*a z)
    (hw : block q z (z-1)<a (z-1)+2*mult q z) :
    Bad z ∧ Earlier (p*q*z) := by
  have h₀ := h.other_small (by omega : 0<z-1) (by omega) hs
  have h₁ := (step_charge (by omega) h₀).trans_lt hw
  rw [mul_comm 2] at h₁
  have := Nat.lt_of_mul_lt_mul_left (Nat.lt_of_add_lt_add_left h₁)
  have := increasing (show z-1<z by omega)
  have hb : Bad z := ⟨by omega,hc,by omega,by omega,by omega⟩
  have h₃ : 1<p*q := h.hp.one_lt.trans_le (Nat.le_mul_of_pos_right p h.hq.pos)
  exact ⟨hb,z,by simpa using Nat.mul_lt_mul_of_pos_right h₃ (show 0<z by omega),hb⟩

theorem First.no_small_pair (h : First p q z) (hz : 3≤z)
    (hs : block p z (z-1)≤lost p q z*a z) :
    a (z-1)+mult q z≤block q z (z-1) := by
  have h₀ := h.other_small (by omega : 0<z-1) (by omega) hs
  have h₁ := increasing (show z-1<z by omega)
  exact (Nat.add_le_add_left (Nat.le_mul_of_pos_right _ (by omega : 0<a z-a (z-1))) _).trans
    (step_charge (by omega) h₀)

theorem First.simple (h : First p q z) (hz : 26≤z) (hc : ¬z.Prime)
    (hs : block p z (z-1)≤a z) (hw : block q z (z-1)<a (z-1)+2*mult q z) :
    Bad z ∧ Earlier (p*q*z) :=
  h.asymmetric hz hc (hs.trans (Nat.le_mul_of_pos_left _
    (Nat.sub_pos_of_lt h.hd))) hw

end A211384Track20
#print axioms A211384Track20.First.asymmetric
#print axioms A211384Track20.First.no_small_pair
#print axioms A211384Track20.First.simple
