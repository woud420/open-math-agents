import A211384Track21Grid

/-!
# Descent using only the interior of the two blocks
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


def narrow (p z : ℕ) :=
  beforeLast p z+remAt p z*a (z-1)<baseAt p z*2

theorem narrow_descent (hp : 1<p) (hz : 26≤z) (hc : ¬z.Prime)
    (hi : mult p (z-1)< mult p z) (hn : narrow p z) : Bad z := by
  have h₁ := Nat.lt_of_mul_lt_mul_left ((inside_charge hp (by omega) hi).trans_lt hn)
  have := increasing (show z-1<z by omega)
  exact ⟨by omega,hc,by omega,by omega,by omega⟩

theorem First.grid_descent (h : First p q z) (hz : 26≤z) (hc : ¬z.Prime)
    (hs : factorG p q z≤a z/M z) (hp : narrow p z) (hq : narrow q z) :
    Bad z ∧ Earlier (p*q*z) := by
  have hb : Bad z := by
    rcases (h.greedy_rise (by omega) hs).2 with hu|hv
    · exact narrow_descent h.hp.one_lt hz hc hu hp
    exact narrow_descent h.hq.one_lt hz hc hv hq
  have h₀ : 1<p*q := h.hp.one_lt.trans_le (Nat.le_mul_of_pos_right p h.hq.pos)
  exact ⟨hb,z,by simpa using Nat.mul_lt_mul_of_pos_right h₀ (show 0<z by omega),hb⟩

theorem First.one_grid (h : First p q z) (hz : 26≤z) (hc : ¬z.Prime)
    (hs : block p z (z-1)≤lost p q z*a z) (hq : narrow q z) :
    Bad z ∧ Earlier (p*q*z) := by
  have hb := narrow_descent h.hq.one_lt hz hc (h.other_small (by omega) (by omega) hs) hq
  have h₀ : 1<p*q := h.hp.one_lt.trans_le (Nat.le_mul_of_pos_right p h.hq.pos)
  exact ⟨hb,z,by simpa using Nat.mul_lt_mul_of_pos_right h₀ (show 0<z by omega),hb⟩

end A211384Track20
#print axioms A211384Track20.narrow_descent
#print axioms A211384Track20.First.grid_descent
#print axioms A211384Track20.First.one_grid
