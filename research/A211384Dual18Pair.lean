import A211384Dual18Contract

/-!
# A test for an earlier counterexample from two prime deletions

The available least common multiple must pay for both the gain
and the growth at the largest prime. The test uses only lower terms
when the jump multiplier is specified.
-/
namespace A211384Dual18
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy
open A211384Global A211384Edge A211384Prong A211384GreedyTable.Fifth
open A211384GrowthTriple A211384Short A211384EvenTriple A211384Jump17 A211384Drop
set_option maxHeartbeats 3500000
set_option maxRecDepth 48000
variable {d p q r x y v t k m n : ℕ} {S : Finset ℕ}


variable {K R : ℕ}

theorem target_union (hd : 7≤d) (hv : mult 2 d=2) (he : ¬Earlier (2*d))
    (hp : p∈d.primeFactors) (hq : q∈d.primeFactors) :
    (max p q)^12 * gain (d/p) (d/q)^5 ≤ 2^17 * unionRows d p q^5 := by
  obtain ⟨hpr,hpd,hd'⟩ := Nat.mem_primeFactors.mp hp
  obtain ⟨hqr,hqd,_⟩ := Nat.mem_primeFactors.mp hq
  have hx := prior_target (p:=1) (m:=d) (by omega) (by simpa using hv) (by simpa using he)
    (by decide) hpr.pos (show 2*(1*d)=p*(2*(d/p)) by rw [mul_left_comm p,Nat.mul_div_cancel' hpd,one_mul])
  have hy := prior_target (p:=1) (m:=d) (by omega) (by simpa using hv) (by simpa using he)
    (by decide) hqr.pos (show 2*(1*d)=q*(2*(d/q)) by rw [mul_left_comm q,Nat.mul_div_cancel' hqd,one_mul])
  have hl : 0<afterUnion d p q := Nat.lcm_pos
    (hpr.pos.trans_le (mult_lower (Nat.mul_pos (by decide) (row_pos hp)) _))
    (hqr.pos.trans_le (mult_lower (Nat.mul_pos (by decide) (row_pos hq)) _))
  have hu : (max p q)^12 ≤ 2^12*afterUnion d p q^5 := by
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

theorem row_exact (hd : 7≤d) (hp : p∈d.primeFactors) (hk : 0<k)
    (ha : a d=R*M d) (hw : mult k d=v) (j : ℕ) :
    mult p (d/p)=R * AnyJump.lowerTerms p (d/p) k v R j := by
  have he := Nat.mul_div_cancel' (Nat.dvd_of_mem_primeFactors hp)
  exact AnyJump.jump_eq (Nat.prime_of_mem_primeFactors hp) (by omega) hk (by rwa [he]) (by rwa [he]) j

theorem pair_descent (hd : 7≤d) (hv : mult 2 d=2)
    (hp : p∈d.primeFactors) (hq : q∈d.primeFactors)
    (ha : a d=R*M d) (i j : ℕ)
    (hb : let X := AnyJump.lowerTerms p (d/p) 2 2 R i
          let Y := AnyJump.lowerTerms q (d/q) 2 2 R j
          2^17*(R*X.lcm Y)^5 < (max p q)^12*gain (d/p) (d/q)^5) :
    Earlier (2*d) := by
  by_contra he
  have h := target_union hd hv he hp hq
  rw [unionRows,row_exact hd hp (by decide : 0<2) ha hv i,row_exact hd hq
    (by decide : 0<2) ha hv j,Nat.lcm_mul_left] at h
  exact hb.not_ge h

theorem large_union (hd : 7≤d) (hv : mult 2 d=2) (he : ¬Earlier (2*d)) (hh : ¬Prior d) :
    ∃ p∈largeRows d, ∃ q∈largeRows d, p≠q ∧
      (max p q)^12*83^5 ≤ 2^17*unionRows d p q^5 := by
  obtain ⟨p,hp,q,hq,hpq,hg⟩ := (broad_gain hd hv).resolve_left hh
  exact ⟨p,hp,q,hq,hpq,(Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hg _)).trans
    (target_union hd hv he (Finset.mem_filter.mp hp).1 (Finset.mem_filter.mp hq).1)⟩

end A211384Dual18
#print axioms A211384Dual18.pair_descent
#print axioms A211384Dual18.large_union
