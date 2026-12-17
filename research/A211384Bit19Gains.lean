import A211384Bit19Classify

/-!
# The two-row gcd and lcm tests at any drop
-/
namespace A211384Bit19
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy
open A211384Global A211384Edge A211384Prong A211384GreedyTable.Fifth
open A211384GrowthTriple A211384Short A211384EvenTriple A211384Jump17 Finset
open A211384Dual18 A211384Edge18
set_option maxHeartbeats 25000000
set_option maxRecDepth 48000
variable {N n p q r d u v z m x y t k C H i B : ℕ}

theorem one_row (h : Four) (hd : 35≤d) (hp : p∈d.primeFactors) :
    p^49 ≤ 2^49*mult p (2*(d/p))^20 := by
  have hx := row_pos hp
  have ht := Nat.mul_div_cancel' (Nat.dvd_of_mem_primeFactors hp)
  have he : 1*(2*d)=p*(2*(d/p)) := by rw [one_mul,mul_left_comm p,ht]
  have ha : 1*a (2*d)=mult p (2*(d/p))*a (2*(d/p)) := by rw [←mult_eq,mul_left_comm p,ht,one_mul]
  have hu := Nat.div_le_self d p
  simpa only [one_pow,mul_one] using A211384Reflect19.all_49_bound h
    (by omega : 0<2*d) (by omega : 0<2*(d/p)) (by omega) (by omega) he ha

theorem after_lower (h : Four) (hd : 35≤d) (hp : p∈d.primeFactors) (hq : q∈d.primeFactors) :
    (max p q)^49 ≤ 2^49*afterUnion d p q^20 := by
  have hl : 0<afterUnion d p q := Nat.lcm_pos
    ((Nat.prime_of_mem_primeFactors hp).pos.trans_le (mult_lower (Nat.mul_pos (by decide) (row_pos hp)) _))
    ((Nat.prime_of_mem_primeFactors hq).pos.trans_le (mult_lower (Nat.mul_pos (by decide) (row_pos hq)) _))
  rcases le_total p q with ht|ht
  · rw [max_eq_right ht]
    exact (one_row h hd hq).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left
      (Nat.le_of_dvd hl (Nat.dvd_lcm_right ..)) _))
  rw [max_eq_left ht]
  exact (one_row h hd hp).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left
    (Nat.le_of_dvd hl (Nat.dvd_lcm_left ..)) _))

theorem gain_bound (h : Four) (hd : 35≤d) (hp : p∈d.primeFactors) (hq : q∈d.primeFactors) :
    (max p q)^49 * gain (d/p) (d/q)^20 ≤ 2^49*(mult 2 d * unionRows d p q)^20 := by
  apply (Nat.mul_le_mul_right _ (after_lower h hd hp hq)).trans
  rw [mul_assoc,←mul_pow,mul_comm (afterUnion ..),
    exact_union (by omega) (Nat.dvd_of_mem_primeFactors hp) (Nat.dvd_of_mem_primeFactors hq)]

theorem earlier_test_blocked (h : Four) (hd : 7≤d) (hv : mult 2 d=2)
    (hp : p∈d.primeFactors) (hq : q∈d.primeFactors) :
    (max p q)^12 * gain (d/p) (d/q)^5 ≤ 2^17*unionRows d p q^5 := by
  have hh := low_double hd hv
  have h₁ := (Nat.prime_of_mem_primeFactors hp).two_le.trans (le_max_left p q)
  have hx : (max p q)^12 ≤ 2^12*afterUnion d p q^5 := by
    have ht := after_lower h (by omega) hp hq
    simpa only [one_pow,mul_one] using weaken (p:=1) (q:=max p q)
      (by omega) (show 1≤afterUnion d p q by
        apply Nat.lcm_pos
        · exact (Nat.prime_of_mem_primeFactors hp).pos.trans_le (mult_lower (Nat.mul_pos (by decide) (row_pos hp)) _)
        exact (Nat.prime_of_mem_primeFactors hq).pos.trans_le (mult_lower (Nat.mul_pos (by decide) (row_pos hq)) _))
      (by simpa only [one_pow,mul_one] using ht)
  apply (Nat.mul_le_mul_right _ hx).trans
  rw [mul_assoc,←mul_pow,mul_comm (afterUnion ..),
    exact_union (by omega) (Nat.dvd_of_mem_primeFactors hp) (Nat.dvd_of_mem_primeFactors hq),hv,
    mul_pow,←mul_assoc]
  exact le_rfl

end A211384Bit19
#print axioms A211384Bit19.one_row
#print axioms A211384Bit19.gain_bound
#print axioms A211384Bit19.earlier_test_blocked
