import A211384Track22FiniteGreedyOriginDebtGrowth

/-!
# Exact multiplier balances in a prime square and a two-prime peak
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem origin_debt_mono_q (hp : IsPrime p) (hz : 0<z) (hi : 0< i) (hd : i∣z)
    (he : ¬p∣z/i) : originDebtQ p i∣originDebtQ p z :=
  Nat.dvd_trans (Nat.dvd_mul_right ..) (origin_debt_rises hp hz hi hd he)

theorem origin_debt_cross (hp : IsPrime p) (hq : IsPrime q) (hne : p≠q) (hz : 0<z) :
    originDebtQ p z*G p q z ∣ originDebtQ p (q*z) := by
  have ht : ¬p∣q := fun h=>hne ((Nat.prime_dvd_prime_iff_eq (prime_iff.mp hp) (prime_iff.mp hq)).mp h)
  have hv := origin_debt_rises hp (Nat.mul_pos (Nat.zero_lt_of_lt hq.large) hz) hz
    (Nat.dvd_mul_left ..) (by rw [Nat.mul_div_cancel _ hz];exact ht)
  rwa [Nat.mul_div_cancel _ hz] at hv

theorem Peak.origin_debt_cell (h : Peak p p z) (hi : CornerIndex z i) (hl : 1< i) :
    (∏ u∈originRows p i,originRawLow 0 p u)*originDebtQ p (p*i) ≤
      (∏ u∈originRows p i,originRawHigh 0 p u)*originDebtQ p i := by
  have hp := h.pair.left
  have hp' := Nat.zero_lt_of_lt hp.large
  have hv := h.before p p i h.pair hl (Nat.mul_lt_mul_of_pos_left hi.2.1 (Nat.mul_pos hp' hp'))
  change originRawColumn 0 p i*_≤_
  rw [origin_debt_column hp hi.1,←origin_raw_parallel_product hp hi.1,
    origin_debt_column hp (Nat.mul_pos hp' hi.1)]
  apply le_trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hv))
  exact le_of_eq (by ac_rfl)

theorem Peak.origin_debt_total (h : Peak p p z) (he : a (p*z)=modulus (p*z)) :
    slots p p z*originDebtQ p z*
      (∏ j∈originBoard p (originCaps p z),originRawHigh 0 p j) <
      originDebtQ p (p*z)*(∏ j∈originBoard p (originCaps p z),originRawLow 0 p j) := by
  have hp := h.pair.left
  have hp' := Nat.zero_lt_of_lt hp.large
  have hz := Nat.zero_lt_of_lt h.base
  have hv := (coface_price hp.large hp.large hz).1
  rw [show Q p z=K p z by rw [Q,K,he]] at hv
  rw [origin_board_all hp hz,←origin_raw_parallel_stem hp hz]
  change _*originRawStem 0 p (p*z)<_*originRawStem 0 p z
  rw [origin_debt_stem hp hz,origin_debt_stem hp (Nat.mul_pos hp' hz)]
  convert Nat.mul_lt_mul_of_pos_left hv (Nat.mul_pos (origin_debt_q_pos hp' hz)
    (origin_debt_q_pos hp' (Nat.mul_pos hp' hz))) using 1 <;> ac_rfl

end A211384Rounding
#print axioms A211384Rounding.Peak.origin_debt_total
#print axioms A211384Rounding.Peak.origin_debt_cell
#print axioms A211384Rounding.origin_debt_cross
