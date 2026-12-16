import A211384TripleSplitGcd

/-!
# Overlapping intervals at five and seven times an adjustable odd factor
-/
namespace A211384Short
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy
open A211384Global A211384Edge A211384Prong A211384GreedyTable.Fifth
set_option maxHeartbeats 5000000
set_option maxRecDepth 48000

namespace Triple
open A211384GrowthTriple
variable {p q r k x G C : ℕ}

private theorem window (hp : 2≤p) (hq : 9*k<q) (hr : 1<r)
    (hk : 0<k) (ho : ¬2∣k) (_hx : 3*p ≤ 2*x) (hx' : 5*x ≤ 9*p)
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
    (Nat.pos_of_mul_pos_right (show 0<y*k by omega)) (.inr ho) (.inl hx₀)
    (Nat.mul_lt_mul_of_pos_right (by nlinarith) (by omega))
    (Nat.mul_lt_mul_of_pos_right hh (by omega)) hb.1

theorem two_windows (hp : p.Prime) (hr : 1<r)
    (hk : 0<k) (ho : ¬2∣k) (hq : 63*k<q) (hl : 500≤p*(5*k)*r)
    (he : ¬Decrease (2*(p*q*r))) (h : Bound (2*(p*q*r)) p q r G C) (hg : 0<G) :
    512*G^2 < C^2 := by
  let x := 2*((3*p+1)/4)+1
  have hx : 3*p ≤ 2*x ∧ 5*x≤9*p := by
    by_cases hp' : 5 ≤ p
    · unfold x;omega
    have h₁ : p≠4 := by rintro rfl;revert hp;decide
    rcases (show p=2 ∨ p=3 by have := hp.two_le;omega) with rfl|rfl <;> decide
  have h₁ := window hp.two_le (k:=5*k) (by omega) hr (by omega) (by omega)
    hx.1 hx.2 (by unfold x;omega) he h
  have h₂ := window hp.two_le (k:=7*k) (by omega) hr (by omega) (by omega)
    hx.1 hx.2 (by unfold x;omega) he h
  refine A211384GrowthTriple.overlap he h₁ h₂ hl ?_ ?_ ?_ hg
  · exact Nat.mul_le_mul_right _ (by
      rw [←mul_assoc,←mul_assoc];exact Nat.mul_le_mul_right _ (by omega))
  · rw [←mul_assoc,←mul_assoc p,←mul_assoc x,←mul_assoc]
    exact Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_pos_right
      (by have := hp.two_le;omega) hk) (by omega)
  rw [←mul_assoc 2,←mul_assoc 2,←mul_assoc x]
  exact Nat.mul_lt_mul_of_pos_right ((Nat.mul_le_mul_right k
    (show x*7 ≤ 2*p*63 by omega)).trans_lt (by
      rw [mul_assoc];exact Nat.mul_lt_mul_of_pos_left hq (by have := hp.pos;omega))) (by omega)

end Triple

end A211384Short
#print axioms A211384Short.Triple.two_windows
