import A211384Track21RatioSquareFar

/-!
# Descent below the first permitted nonunit step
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


/-- Distance from a(z-1) to the first multiple of d strictly above a(z-1)+1. -/
def clearance (z d : ℕ) := d - (a (z-1)+1)%d + 1

def insideLimit (p z k : ℕ) :=
  beforeLast p z+remAt p z*a (z-1)<baseAt p z*k

theorem clearance_two (hd : 0<d) : 2≤clearance z d := by
  unfold clearance
  have := Nat.mod_lt (a (z-1)+1) hd
  omega

theorem clearance_step (hz : 1<z) (hd : d∣a z)
    (hi : a z-a (z-1)<clearance z d) : a z=a (z-1)+1 := by
  have ha := increasing (show z-1<z by omega)
  have hd' := Nat.pos_of_dvd_of_pos hd (pos _ (by omega : 0<z))
  have hm := Nat.mod_lt (a (z-1)+1) hd'
  have he := Nat.mod_add_div (a (z-1)+1) d
  by_contra hne
  have hh := Nat.le_of_dvd (show 0<a z-d*((a (z-1)+1)/d) by omega)
    (Nat.dvd_sub hd (dvd_mul_right d _))
  unfold clearance at hi
  omega

theorem clearance_descent (hp : 1<p) (hz : 26≤z) (hc : ¬z.Prime)
    (hi : mult p (z-1)< mult p z) (hd : d∣a z)
    (hn : insideLimit p z (clearance z d)) : Bad z := by
  have h₁ := Nat.lt_of_mul_lt_mul_left ((inside_charge hp (by omega) hi).trans_lt hn)
  exact ⟨by omega,hc,by omega,by omega,clearance_step (by omega) hd h₁⟩

theorem First.clearance_descent (h : First p q z)
    (hz : 26≤z) (hc : ¬z.Prime) (hd : d∣a z)
    (hs : factorG p q z≤a z/M z ∨
      (2*upperG p q z≤factorG p q z ∧ a z≤2*a (z-1)))
    (hp : insideLimit p z (clearance z d)) (hq : insideLimit q z (clearance z d)) :
    Bad z ∧ Earlier (p*q*z) := by
  have hr : mult p (z-1)< mult p z ∨ mult q (z-1)< mult q z := by
    rcases hs with hs|⟨hs,ha⟩
    · exact (h.greedy_rise (by omega) hs).2
    exact h.force_rise (by omega) (by omega) hs ha
  have hb : Bad z := by
    rcases hr with hi|hi
    · exact A211384Track20.clearance_descent h.hp.one_lt hz hc hi hd hp
    exact A211384Track20.clearance_descent h.hq.one_lt hz hc hi hd hq
  have h₀ : 1<p*q := h.hp.one_lt.trans_le (Nat.le_mul_of_pos_right p h.hq.pos)
  exact ⟨hb,z,by simpa using Nat.mul_lt_mul_of_pos_right h₀ (show 0<z by omega),hb⟩

end A211384Track20
#print axioms A211384Track20.clearance_two
#print axioms A211384Track20.clearance_step
#print axioms A211384Track20.clearance_descent
#print axioms A211384Track20.First.clearance_descent
