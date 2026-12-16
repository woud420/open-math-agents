import A211384GrowthTripleHighOdd

/-!
# The odd first prime allows every scaling factor
-/
namespace A211384GrowthTriple
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy
open A211384Global A211384Edge A211384Prong A211384Tri A211384GreedyTable.Fifth
set_option maxHeartbeats 6000000
set_option maxRecDepth 48000
variable {N n p q r d u v z m x y l : ℕ}

open A211384Short.Triple
variable {k t s : ℕ}

private theorem odd_scale (hp : 0<p) (hq : 37≤q) (hr : 0<r) (hn : 2500000<p*q*r) :
    ∃ k, 0<k ∧ 36*k<q ∧ 48000≤p*(2*k)*r := by
  by_cases h : 24000≤p*r
  · exact ⟨1,by decide,by omega,by nlinarith⟩
  let k := 24000/(p*r)+1
  have h₀ := Nat.mul_pos hp hr
  have h₁ := Nat.div_mul_le_self 24000 (p*r)
  have h₂ := Nat.mod_add_div 24000 (p*r)
  rw [mul_comm (p*r)] at h₂
  have h₃ := Nat.mod_lt 24000 h₀
  have h₄ : 24000 ≤ k*(p*r) ∧ k*(p*r) ≤ 48000 := by
    unfold k
    rw [add_mul,one_mul]
    omega
  refine ⟨k,Nat.succ_pos _,?_,?_⟩
  · apply Nat.lt_of_mul_lt_mul_right (a:=p*r)
    rw [mul_assoc]
    rw [show q*(p*r)=p*q*r by ring]
    omega
  rw [show p*(2*k)*r = 2*(k*(p*r)) by ring]
  omega

theorem odd_cost (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hq' : 37≤q)
    (ho : ¬2∣p) (hv : mult 2 (p*q*r)=2) (he : ¬Decrease (2*(p*q*r))) :
    2^41 * common p q r < cost p q r := by
  have hn := low_double ((show 7≤8 by decide).trans (eight hp hq hr)) hv
  obtain ⟨k,hk,hl,hu⟩ := odd_scale hp.pos hq' hr.pos hn
  have hh' := odd_three_windows hp hr.one_lt hk ho hl hu he (G:=common p q r) (C:=2*cost p q r)
    (charge hp hq hr he (by omega) hv) (common_pos hp.pos q hr.pos)
  by_contra! h
  have h₀ := Nat.pow_le_pow_left (Nat.mul_le_mul_left 2 h) 3
  rw [mul_pow 2 (2^41*_),mul_pow (2^41)] at h₀
  omega

theorem minimal_expense (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (ho : p<q)
    (hv : mult 2 (p*q*r)=2) (he : ¬Decrease (2*(p*q*r))) : 12 ≤ expense p q := by
  have h := all_cost hp hq hr ho hv he
  have h₀ := pow_pos (common_pos hp.pos q hr.pos) 2
  by_contra! ha
  have := Nat.pow_le_pow_left (show cost p q r≤11 by have := cost_le hp.pos hq.pos r;omega) 2
  omega

end A211384GrowthTriple
#print axioms A211384GrowthTriple.odd_cost
#print axioms A211384GrowthTriple.minimal_expense
