import A211384GrowthTripleCross

/-!
# Simultaneous restrictions on a full rectangle of earlier balance ratios
-/
namespace A211384GrowthTriple
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy
open A211384Global A211384Edge A211384Prong A211384Tri A211384GreedyTable.Fifth
set_option maxHeartbeats 6000000
set_option maxRecDepth 48000
variable {N n p q r d u v z m x y l : ℕ}
open A211384Short.Triple
variable {k D H t : ℕ}

variable {L : ℕ}

theorem rectangle (hq : 0<q) (hr : 0<r) (hL : 0<L)
    (ht : L*(a (2*(2*q*r))*singles 2 q r) ≤ (2*H)*pairs 2 q r)
    (hx : 3*q≤2*x) (hx' : 5*x≤9*q) (hy : 2*r≤3*y) (hy' : 15*y<11*r) :
    3*L*mult 3 x*amount 3 x y*a r < 8*H*mult 2 q*pairs 3 x y*a y := by
  have h₀ := Nat.mul_le_mul hx hy
  have h₁ := Nat.mul_lt_mul_of_pos_left hy' (show 0<5*x by omega)
  have h₂ := Nat.mul_le_mul_right (11*r) hx'
  exact cross hq hr (by omega) (by omega) hL (by nlinarith [Nat.mul_pos hq hr])
    (by nlinarith) hy ht

theorem top_edge (hq : 3≤q) (hr : 0<r) (hq' : q<r) (hL : 0<L)
    (ht : L*(a (2*(2*q*r))*singles 2 q r) ≤ (2*H)*pairs 2 q r)
    (hx : 3*q≤2*x) (hx' : x<2*q) (hy : 2*r≤3*y) (hy' : 3*y≤2*r+1) :
    3*L*mult 3 x*amount 3 x y*a r < 8*H*mult 2 q*pairs 3 x y*a y := by
  have h₀ := Nat.mul_le_mul hx hy
  have h₁ := Nat.mul_le_mul_left x hy'
  have h₂ := Nat.mul_le_mul_right r (show x+1≤2*q by omega)
  exact cross (by omega) hr (by omega) (by omega) hL (by nlinarith) (by nlinarith) hy ht

theorem even_constraints (hq : q.Prime) (hr : r.Prime) (hq₀ : 3≤q) (hqr : q<r)
    (hv : mult 2 (2*q*r)=2) (hw : 2 < mult 2 (2*q*r-1))
    (hd : M (2*q*r)*singles 2 q r*L ∣ pairs 2 q r*A211384Short.Triple.overlap 2 q r) :
    ∃ H, (H=1 ∨ H=2 ∧ mult 2 (2*q*r-1)=3) ∧
      3*L*mult 3 q*mult 3 r*amount 3 q r < 8*H*mult 2 q*mult 2 r*pairs 3 q r ∧
      (∀ x y, 3*q≤2*x → 5*x≤9*q → 2*r≤3*y → 15*y<11*r →
        3*L*mult 3 x*amount 3 x y*a r < 8*H*mult 2 q*pairs 3 x y*a y) ∧
      (∀ x, 3*q≤2*x → x<2*q → (x<r ∨ x+2≤2*q ∨ r%3=1) →
        3*L*mult 3 x*amount 3 x ((2*r+2)/3)*a r <
          8*H*mult 2 q*pairs 3 x ((2*r+2)/3)*a ((2*r+2)/3)) := by
  obtain ⟨H,hH,ht⟩ := even_upper hq hr hq₀ hv hw hd
  have hL := Nat.pos_of_mul_pos_left (Nat.pos_of_dvd_of_pos hd
    (Nat.mul_pos (pairs_pos Nat.prime_two.pos hq.pos hr.pos) (overlap_pos Nat.prime_two.pos q r)))
  refine ⟨H,hH,direct hq.pos hr.pos hL ht,fun _ _ => rectangle hq.pos hr.pos hL ht,?_⟩
  intro x hx hx' hxx
  by_cases h : 3*((2*r+2)/3)≤2*r+1
  · exact top_edge hq₀ hr.pos hqr hL ht hx hx' (by omega) h
  have h₀ := Nat.mul_le_mul hx (show 2*r≤3*((2*r+2)/3) by omega)
  have h₁ := Nat.mul_le_mul_left x (show 3*((2*r+2)/3)≤2*r+2 by omega)
  have h₂ := Nat.mul_le_mul_right r (show x+1≤2*q by omega)
  by_cases hx₀ : x+2≤2*q
  · have := Nat.mul_le_mul_right r hx₀
    exact cross hq.pos hr.pos (by omega) (by omega) hL (by nlinarith) (by nlinarith) (by omega) ht
  have := show x<r by omega
  exact cross hq.pos hr.pos (by omega) (by omega) hL (by nlinarith) (by nlinarith) (by omega) ht

end A211384GrowthTriple
#print axioms A211384GrowthTriple.rectangle
#print axioms A211384GrowthTriple.top_edge
#print axioms A211384GrowthTriple.even_constraints
