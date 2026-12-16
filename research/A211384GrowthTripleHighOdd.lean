import A211384GrowthTripleHighCost

/-!
# Three windows for smaller q and odd p
-/
namespace A211384GrowthTriple
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy
open A211384Global A211384Edge A211384Prong A211384Tri A211384GreedyTable.Fifth
set_option maxHeartbeats 6000000
set_option maxRecDepth 48000
variable {N n p q r d u v z m x y l : ℕ}

open A211384Short.Triple
variable {k t s : ℕ}
variable {G C : ℕ}
theorem odd_window (hp : 2≤p) (hq : 9*k<q) (hr : 1<r)
    (hk : 0<k) (ho : ¬2∣p) (_hx : 3*p ≤ 2*x) (hx' : 5*x ≤ 9*p)
    (hx₀ : ¬2∣x) (he : ¬Decrease (2*(p*q*r))) (h : Bound (2*(p*q*r)) p q r G C) :
    G*a (x*k*r) ≤ C*a (p*k*r) := by
  let y := (q+k-1)/k
  have hb : q ≤ y*k ∧ y*k < q+k := by
    have h₀ := Nat.div_mul_le_self (q+k-1) k
    have h₁ := Nat.mod_lt (q+k-1) hk
    have h₂ := Nat.mod_add_div (q+k-1) k
    rw [mul_comm k] at h₂
    unfold y;omega
  have hh : x*y*k < 2*p*q := by
    have h₀ := Nat.mul_le_mul hx' hb.2.le
    have h₁ := Nat.mul_lt_mul_of_pos_left hq (by omega : 0<p)
    nlinarith
  rw [←mul_assoc 2,←mul_assoc 2] at he h
  exact interval he h (by omega) hr hk (by omega)
    (Nat.pos_of_mul_pos_right (show 0<y*k by omega)) (.inl ho) (.inl hx₀)
    (Nat.mul_lt_mul_of_pos_right (by nlinarith) (by omega))
    (Nat.mul_lt_mul_of_pos_right hh (by omega)) hb.1

theorem odd_three_windows (hp : p.Prime) (hr : 1<r)
    (hk : 0<k) (ho : ¬2∣p) (hq : 36*k<q) (hl : 48000≤p*(2*k)*r)
    (he : ¬Decrease (2*(p*q*r))) (h : Bound (2*(p*q*r)) p q r G C) (hg : 0<G) :
    2^128*G^3 < C^3 := by
  let x := 2*((3*p+1)/4)+1
  have hx : 3*p < 2*x ∧ 5*x≤9*p := by
    by_cases hp' : 5 ≤ p
    · unfold x;omega
    have h₁ : p≠4 := by rintro rfl;revert hp;decide
    have hp'' : p=3 := by have := hp.two_le;omega
    subst p;decide
  have h₁ := odd_window hp.two_le (k:=2*k) (by omega) hr (by omega) ho
    hx.1.le hx.2 (by unfold x;omega) he h
  have h₂ := odd_window hp.two_le (k:=3*k) (by omega) hr (by omega) ho
    hx.1.le hx.2 (by unfold x;omega) he h
  have h₃ := odd_window hp.two_le (k:=4*k) (by omega) hr (by omega) ho
    hx.1.le hx.2 (by unfold x;omega) he h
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
    (show x*4 ≤ 2*p*36 by omega)).trans_lt (by
      rw [mul_assoc];exact Nat.mul_lt_mul_of_pos_left hq (by have := hp.pos;omega))) (by omega)


end A211384GrowthTriple
#print axioms A211384GrowthTriple.odd_three_windows
