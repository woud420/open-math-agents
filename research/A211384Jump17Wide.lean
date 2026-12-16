import A211384Jump17Short

/-!
# A second scale when the larger prime is at least 64
-/
namespace A211384Jump17
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy
open A211384Global A211384Edge A211384Prong A211384GreedyTable.Fifth
open A211384GrowthTriple
set_option maxHeartbeats 4000000
set_option maxRecDepth 48000
variable {N n p q x y k K r d l m : ℕ}

private theorem select_k (hp : 0<p) (hq : 64≤q) (hr : 0<r) (hn : 2500000<p*q*r) :
    ∃ k, 0<k ∧ ¬2∣k ∧ 63*k<q ∧ 12000≤p*(5*k)*r := by
  by_cases h : 2400≤p*r
  · exact ⟨1,by decide,by decide,by omega,by nlinarith⟩
  let k := 2*(1200/(p*r))+3
  have h₀ := Nat.mul_pos hp hr
  have h₁ := Nat.div_mul_le_self 1200 (p*r)
  have h₂ := Nat.mod_add_div 1200 (p*r)
  rw [mul_comm (p*r)] at h₂
  have h₃ := Nat.mod_lt 1200 h₀
  have h₄ : 2400 ≤ k*(p*r) ∧ k*(p*r) ≤ 9600 := by
    unfold k
    rw [add_mul,mul_assoc]
    omega
  refine ⟨k,by unfold k;omega,by unfold k;omega,?_,?_⟩
  · apply Nat.lt_of_mul_lt_mul_right (a:=p*r)
    rw [mul_assoc]
    rw [show q*(p*r)=p*q*r by ring]
    omega
  rw [show p*(5*k)*r = 5*(k*(p*r)) by ring]
  omega

private theorem one_window (hp : 2≤p) (hq : 9*k<q) (hr : 1<r)
    (hk : 0<k) (ho : ¬2∣k) (_hx : 3*p ≤ 2*x) (hx' : 5*x ≤ 9*p)
    (hx₀ : ¬2∣x) (he : ¬Decrease (2*(p*q*r))) (h : Cap p q r 262143) :
    a (x*k*r) ≤ 262143*a (p*k*r) := by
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
  exact A211384Jump17.interval he h (by omega) hr hk (by omega)
    (Nat.pos_of_mul_pos_right (show 0<y*k by omega)) (.inr ho) (.inl hx₀)
    (by rw [← mul_assoc 2, ← mul_assoc 2]
        exact Nat.mul_lt_mul_of_pos_right (by nlinarith) (by omega))
    (by rw [← mul_assoc 2, ← mul_assoc 2]
        exact Nat.mul_lt_mul_of_pos_right hh (by omega)) hb.1

theorem wide (hp : p.Prime) (hq : 64≤q) (hr : 1<r)
    (hn : 2500000<p*q*r) (he : ¬Decrease (2*(p*q*r))) (h : Cap p q r 262143) : False := by
  obtain ⟨k,hk,ho,hq',hl⟩ := select_k hp.pos hq (by omega) hn
  let x := 2*((3*p+1)/4)+1
  have hx : 3*p ≤ 2*x ∧ 5*x≤9*p := by
    by_cases hp' : 5 ≤ p
    · unfold x;omega
    have h₁ : p≠4 := by rintro rfl;revert hp;decide
    rcases (show p=2 ∨ p=3 by have := hp.two_le;omega) with rfl|rfl <;> decide
  have h₁ := one_window hp.two_le (k:=5*k) (by omega) hr (by omega) (by omega)
    hx.1 hx.2 (by unfold x;omega) he h
  have h₂ := one_window hp.two_le (k:=7*k) (by omega) hr (by omega) (by omega)
    hx.1 hx.2 (by unfold x;omega) he h
  refine clash he h₁ h₂ hl ?_ ?_ ?_
  · exact Nat.mul_le_mul_right _ (by
      rw [←mul_assoc,←mul_assoc];exact Nat.mul_le_mul_right _ (by omega))
  · rw [←mul_assoc,←mul_assoc p,←mul_assoc x,←mul_assoc]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega))
  rw [←mul_assoc 2,←mul_assoc 2,←mul_assoc x]
  exact Nat.mul_lt_mul_of_pos_right ((Nat.mul_le_mul_right k
    (show x*7 ≤ 2*p*63 by omega)).trans_lt (by
      rw [mul_assoc];exact Nat.mul_lt_mul_of_pos_left hq' (by have := hp.pos;omega))) (by omega)

end A211384Jump17
#print axioms A211384Jump17.wide
