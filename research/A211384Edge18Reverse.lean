import A211384Edge18LargerPair

/-!
# A first crossing at two forces the reverse inequality for every pair
-/
namespace A211384Edge18
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy
open A211384Global A211384Edge A211384Prong A211384GreedyTable.Fifth
open A211384GrowthTriple A211384Short A211384EvenTriple A211384Jump17 Finset
set_option maxHeartbeats 3000000
set_option maxRecDepth 4800
variable {N n p q r d u v z m x y t k C H i B : ℕ}

open A211384Dual18

theorem strong_pair (h : FirstLow d) (hv : mult 2 d=2)
    (hp : p∈d.primeFactors) (hq : q∈d.primeFactors) :
    (max p q)^13 * gain (d/p) (d/q)^5 ≤ 2^18 * unionRows d p q^5 := by
  obtain ⟨hpr,hpd,hd'⟩ := Nat.mem_primeFactors.mp hp
  obtain ⟨hqr,hqd,_⟩ := Nat.mem_primeFactors.mp hq
  have hx := power_target (p:=1) (m:=d) (by simpa using h)
    (by decide) hpr.pos (show 2*(1*d)=p*(2*(d/p)) by rw [mul_left_comm p,Nat.mul_div_cancel' hpd,one_mul])
  have hy := power_target (p:=1) (m:=d) (by simpa using h)
    (by decide) hqr.pos (show 2*(1*d)=q*(2*(d/q)) by rw [mul_left_comm q,Nat.mul_div_cancel' hqd,one_mul])
  have hl : 0<afterUnion d p q := Nat.lcm_pos
    (hpr.pos.trans_le (mult_lower (Nat.mul_pos (by decide) (row_pos hp)) _))
    (hqr.pos.trans_le (mult_lower (Nat.mul_pos (by decide) (row_pos hq)) _))
  have hu : (max p q)^13 ≤ 2^13*afterUnion d p q^5 := by
    rcases le_total p q with h|h
    · rw [max_eq_right h]
      exact hy.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left
        (Nat.le_of_dvd hl (Nat.dvd_lcm_right ..)) _))
    rw [max_eq_left h]
    exact hx.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left
      (Nat.le_of_dvd hl (Nat.dvd_lcm_left ..)) _))
  apply (Nat.mul_le_mul_right _ hu).trans
  rw [mul_assoc,←mul_pow,mul_comm (afterUnion ..),exact_union (Nat.pos_of_ne_zero hd') hpd hqd,hv,
    mul_pow,←mul_assoc]
  exact le_rfl


theorem reverse_pair (h : FirstLow d) (hv : mult 2 d=2)
    (hp : p∈d.primeFactors) (hq : q∈d.primeFactors) :
    (max p q)^12 * gain (d/p) (d/q)^5 ≤ 2^17 * unionRows d p q^5 := by
  have h₀ := strong_pair h hv hp hq
  have h₁ := (Nat.prime_of_mem_primeFactors hp).two_le.trans (le_max_left p q)
  apply Nat.le_of_mul_le_mul_left _ (by decide : 0<2)
  rw [←mul_assoc,←mul_assoc]
  have hh := Nat.mul_le_mul_right ((max p q)^12) h₁
  rw [←pow_succ'] at hh
  exact (Nat.mul_le_mul_right _ hh).trans h₀

theorem no_pair_test (h : FirstLow d) (hv : mult 2 d=2)
    (hp : p∈d.primeFactors) (hq : q∈d.primeFactors)
    (ha : a d=B*M d) (i j : ℕ) :
    let X := AnyJump.lowerTerms p (d/p) 2 2 B i
    let Y := AnyJump.lowerTerms q (d/q) 2 2 B j
    ¬2^17*(B*X.lcm Y)^5 < (max p q)^12*gain (d/p) (d/q)^5 := by
  have hh := h.large
  have hd : 7≤d := by omega
  have hx := reverse_pair h hv hp hq
  rw [unionRows,row_exact hd hp (by decide : 0<2) ha hv i,row_exact hd hq
    (by decide : 0<2) ha hv j,Nat.lcm_mul_left] at hx
  exact hx.not_gt

end A211384Edge18
#print axioms A211384Edge18.strong_pair
#print axioms A211384Edge18.reverse_pair
#print axioms A211384Edge18.no_pair_test
