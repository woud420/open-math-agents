import A211384MidPeak

/-!
# Two overlapping intervals at odd triples
-/
namespace A211384Short
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy
open A211384Global A211384Edge A211384Prong A211384GreedyTable.Fifth
set_option maxHeartbeats 5000000
set_option maxRecDepth 48000

namespace Odd17
open A211384GrowthTriple A211384Short.Triple
variable {p q r n m x y z t k u v d N G C B : ℕ}

theorem slots (hp : 5≤p) (ho : ¬2∣p) (hq : 97≤q) (hs : 7849≤p*q) :
    ∃ x u v : ℕ, 0<x ∧ 0<u ∧ 0<v ∧ q≤5*u ∧ q≤3*v ∧
      x*5*u<2*p*q ∧ x*3*v<2*p*q ∧ p*v≤x*u ∧
      301*(p*u)≤100*(x*v) ∧ u≤q ∧ v≤q := by
  let u := (q+4)/5
  let v := (44*u)/25
  let x := (44*p+24)/25
  have h : 25*v+24≥44*u ∧ 25*x≥44*p ∧ 5*u≥q ∧ v≤q ∧ u≤q ∧
      3*v≥q ∧ 5*u≤3*v ∧ 0<u ∧ 0<v ∧ 0<x := by unfold v u x;omega
  have hh : x*(3*v)<2*p*q := by
    by_cases h₀ : 31≤p
    · have hx : 5*x≤9*p := by unfold x;omega
      have hv : 9*(3*v)<10*q := by unfold v u;omega
      nlinarith only [Nat.mul_le_mul_right (3*v) hx,
        Nat.mul_lt_mul_of_pos_left hv (show 0<p by omega)]
    have hq' : 260≤q := by
      by_contra! hq'
      have := Nat.mul_le_mul (show p≤30 by omega) hq'.le
      omega
    have hx : 7*x≤13*p := by
      unfold x
      interval_cases p <;> omega
    have hv : 13*(3*v)<14*q := by unfold v u;omega
    nlinarith only [Nat.mul_le_mul_right (3*v) hx,
      Nat.mul_lt_mul_of_pos_left hv (show 0<p by omega)]
  have hov : p*v≤x*u := by
    have h₁ : 25*v≤44*u := by unfold v;omega
    have h₂ : 44*p≤25*x := by unfold x;omega
    nlinarith only [Nat.mul_le_mul_left p h₁,Nat.mul_le_mul_right u h₂,Nat.zero_le u]
  refine ⟨x,u,v,h.2.2.2.2.2.2.2.2.2,h.2.2.2.2.2.2.2.1,h.2.2.2.2.2.2.2.2.1,
    by omega,by omega,?_,by rwa [mul_assoc],hov,?_,by omega,by omega⟩
  · rw [mul_assoc]
    exact (Nat.mul_le_mul_left x (by omega)).trans_lt hh
  have h₁ : 7*v≥12*u := by
    by_cases ht : 22≤u
    · unfold v; omega
    have hu : 20≤u := by omega
    unfold v; interval_cases u <;> decide
  nlinarith only [Nat.mul_le_mul h₁ h.2.1,Nat.zero_le (p*u)]

end Odd17

end A211384Short
#print axioms A211384Short.Odd17.slots
