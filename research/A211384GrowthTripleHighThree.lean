import A211384GrowthTripleHighWindows

/-!
# Three overlapping intervals through a tripling
-/
namespace A211384GrowthTriple
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy
open A211384Global A211384Edge A211384Prong A211384Tri A211384GreedyTable.Fifth
set_option maxHeartbeats 6000000
set_option maxRecDepth 48000
variable {N n p q r d u v z m x y l : ℕ}

open A211384Short.Triple
variable {k t s : ℕ}
variable {G C a₁ b₁ a₂ b₂ a₃ b₃ : ℕ}
theorem triple_overlap (he : ¬Decrease N)
    (h₁ : G*a b₁ ≤ C*a a₁) (h₂ : G*a b₂ ≤ C*a a₂) (h₃ : G*a b₃ ≤ C*a a₃)
    (ht : 48000≤a₁) (hs : a₂≤b₁) (hs' : a₃≤b₂) (hl : 3*a₁<b₃)
    (hu : b₃<N) (hg : 0<G) :
    2^128*G^3 < C^3 := by
  have hh := Nat.mul_le_mul_right (a a₁) (high_triple he ht (by omega))
  rw [←mult_eq] at hh
  have h₄ := hh.trans_lt (increasing hl)
  have h₅ := h₂.trans (Nat.mul_le_mul_left _ (increasing.monotone hs))
  have h₆ := h₃.trans (Nat.mul_le_mul_left _ (increasing.monotone hs'))
  apply Nat.lt_of_mul_lt_mul_right (a:=a a₁)
  calc
    _ = G*(G*(G*(2^128*a a₁))) := by ring
    _ < G*(G*(G*a b₃)) := Nat.mul_lt_mul_of_pos_left
      (Nat.mul_lt_mul_of_pos_left (Nat.mul_lt_mul_of_pos_left h₄ hg) hg) hg
    _ ≤ G*(G*(C*a b₂)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ h₆)
    _ = G*(C*(G*a b₂)) := by ring
    _ ≤ G*(C*(C*a b₁)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ h₅)
    _ = C*(C*(G*a b₁)) := by ring
    _ ≤ C*(C*(C*a a₁)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ h₁)
    _ = _ := by ring

theorem high_three_windows (hp : p.Prime) (hr : 1<r)
    (hk : 0<k) (ho : ¬2∣k) (hq : 171*k<q) (hl : 48000≤p*(9*k)*r)
    (he : ¬Decrease (2*(p*q*r))) (h : Bound (2*(p*q*r)) p q r G C) (hg : 0<G) :
    2^128*G^3 < C^3 := by
  let x := 2*((3*p+1)/4)+1
  have hx : 3*p ≤ 2*x ∧ 5*x≤9*p := by
    by_cases hp' : 5 ≤ p
    · unfold x;omega
    have h₁ : p≠4 := by rintro rfl;revert hp;decide
    rcases (show p=2 ∨ p=3 by have := hp.two_le;omega) with rfl|rfl <;> decide
  have h₁ := high_window hp.two_le (k:=9*k) (by omega) hr (by omega) (by omega)
    hx.1 hx.2 (by unfold x;omega) he h
  have h₂ := high_window hp.two_le (k:=13*k) (by omega) hr (by omega) (by omega)
    hx.1 hx.2 (by unfold x;omega) he h
  have h₃ := high_window hp.two_le (k:=19*k) (by omega) hr (by omega) (by omega)
    hx.1 hx.2 (by unfold x;omega) he h
  refine triple_overlap he h₁ h₂ h₃ hl ?_ ?_ ?_ ?_ hg
  · exact Nat.mul_le_mul_right _ (by
      rw [←mul_assoc,←mul_assoc];exact Nat.mul_le_mul_right _ (by omega))
  · exact Nat.mul_le_mul_right _ (by
      rw [←mul_assoc,←mul_assoc];exact Nat.mul_le_mul_right _ (by omega))
  · rw [←mul_assoc,←mul_assoc p,←mul_assoc x,←mul_assoc]
    exact Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_pos_right
      (by have := hp.two_le;omega) hk) (by omega)
  rw [←mul_assoc 2,←mul_assoc 2,←mul_assoc x]
  exact Nat.mul_lt_mul_of_pos_right ((Nat.mul_le_mul_right k
    (show x*19 ≤ 2*p*171 by omega)).trans_lt (by
      rw [mul_assoc];exact Nat.mul_lt_mul_of_pos_left hq (by have := hp.pos;omega))) (by omega)


end A211384GrowthTriple
#print axioms A211384GrowthTriple.high_three_windows
