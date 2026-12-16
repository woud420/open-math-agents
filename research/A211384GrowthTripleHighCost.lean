import A211384GrowthTripleHighThree

/-!
# Two uniform lower bounds for the cost, independent of the order of the primes
-/
namespace A211384GrowthTriple
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy
open A211384Global A211384Edge A211384Prong A211384Tri A211384GreedyTable.Fifth
set_option maxHeartbeats 6000000
set_option maxRecDepth 48000
variable {N n p q r d u v z m x y l : ℕ}

open A211384Short.Triple
variable {k t s : ℕ}

private theorem high_scale (hp : 0<p) (hq : 64≤q) (hr : 0<r) (hn : 2500000<p*q*r) :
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

theorem high_cost (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hq' : 64≤q)
    (hv : mult 2 (p*q*r)=2) (he : ¬Decrease (2*(p*q*r))) :
    2^17 * common p q r < cost p q r := by
  have hn := low_double ((show 7≤8 by decide).trans (eight hp hq hr)) hv
  obtain ⟨k,hk,hh,hl,hu⟩ := high_scale hp.pos hq' hr.pos hn
  have hh' := high_two_windows hp hr.one_lt hk hh hl hu he (G:=common p q r) (C:=2*cost p q r)
    (charge hp hq hr he (by omega) hv) (common_pos hp.pos q hr.pos)
  by_contra! h
  have h₀ := Nat.pow_le_pow_left (Nat.mul_le_mul_left 2 h) 2
  rw [mul_pow 2 (2^17*_),mul_pow (2^17)] at h₀
  omega


private theorem strong_scale (hp : 0<p) (hq : 514≤q) (hr : 0<r) (hn : 2500000<p*q*r) :
    ∃ k, 0<k ∧ ¬2∣k ∧ 171*k<q ∧ 48000≤p*(9*k)*r := by
  by_cases h : 5334≤p*r
  · exact ⟨1,by decide,by decide,by omega,by nlinarith⟩
  by_cases h' : 1778≤p*r
  · exact ⟨3,by decide,by decide,by omega,by nlinarith⟩
  let k := 2*(2667/(p*r))+3
  have h₀ := Nat.mul_pos hp hr
  have h₁ := Nat.div_mul_le_self 2667 (p*r)
  have h₂ := Nat.mod_add_div 2667 (p*r)
  rw [mul_comm (p*r)] at h₂
  have h₃ := Nat.mod_lt 2667 h₀
  have h₄ : 5334 ≤ k*(p*r) ∧ k*(p*r) ≤ 10668 := by
    unfold k
    rw [add_mul,mul_assoc]
    omega
  refine ⟨k,by unfold k;omega,by unfold k;omega,?_,?_⟩
  · apply Nat.lt_of_mul_lt_mul_right (a:=p*r)
    rw [mul_assoc]
    rw [show q*(p*r)=p*q*r by ring]
    omega
  rw [show p*(9*k)*r = 9*(k*(p*r)) by ring]
  omega

theorem strong_cost (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hq' : 514≤q)
    (hv : mult 2 (p*q*r)=2) (he : ¬Decrease (2*(p*q*r))) :
    2^41 * common p q r < cost p q r := by
  have hn := low_double ((show 7≤8 by decide).trans (eight hp hq hr)) hv
  obtain ⟨k,hk,hh,hl,hu⟩ := strong_scale hp.pos hq' hr.pos hn
  have hh' := high_three_windows hp hr.one_lt hk hh hl hu he (G:=common p q r) (C:=2*cost p q r)
    (charge hp hq hr he (by omega) hv) (common_pos hp.pos q hr.pos)
  by_contra! h
  have h₀ := Nat.pow_le_pow_left (Nat.mul_le_mul_left 2 h) 3
  rw [mul_pow 2 (2^41*_),mul_pow (2^41)] at h₀
  omega


end A211384GrowthTriple
#print axioms A211384GrowthTriple.high_cost
#print axioms A211384GrowthTriple.strong_cost
