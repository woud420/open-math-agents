import A211384Track22FiniteGreedyOriginDebtMono

/-!
# The exact overlap in a single prime direction
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

def originDebtQ (p i : Nat) := originDebt (p*i)/originDebt i

theorem origin_raw_zero (hi : 0< i) : originRaw 0 i = multiplier i := by
  rw [originRaw,if_pos (mul_pos_of_step hi)]

theorem origin_raw_zero_product (i : Nat) : originRawClean 0 i=originMult i := by
  apply Finset.prod_congr rfl
  intro u hu
  obtain ⟨hd,hp⟩ := Nat.mem_divisors.mp hu
  exact origin_raw_zero (Nat.pos_of_dvd_of_pos hd (Nat.pos_of_ne_zero hp))

theorem origin_raw_zero_trunk (hi : 0< i) : originRawTrunk 0 i=originMultTrunk i := by
  apply Nat.eq_of_mul_eq_mul_left (mul_pos_of_step hi)
  have hv := origin_raw_clean_eq hi 0
  rwa [origin_raw_zero_product,origin_mult_decomp hi,origin_raw_zero hi,eq_comm] at hv

theorem origin_debt_q_eq (hp : 0<p) (hi : 0< i) :
    originDebtQ p i * originDebt i = originDebt (p*i) :=
  Nat.div_mul_cancel (origin_debt_mono (Nat.mul_pos hp hi) (Nat.dvd_mul_left ..))

theorem origin_debt_q_pos (hp : 0<p) (hi : 0< i) : 0<originDebtQ p i :=
  Nat.pos_of_mul_pos_right (by rw [origin_debt_q_eq hp hi];exact origin_debt_pos (Nat.mul_pos hp hi))

theorem origin_debt_column (hp : IsPrime p) (hi : 0< i) :
    originRawColumn 0 p i = originDebtQ p i * Q p i := by
  have hp' := Nat.zero_lt_of_lt hp.large
  apply Nat.eq_of_mul_eq_mul_right (origin_raw_clean_pos i 0)
  rw [origin_raw_column_eq hp hi,origin_raw_zero_product,origin_raw_zero_product,
    ←origin_debt_eq (Nat.mul_pos hp' hi),←origin_debt_eq hi,Nat.mul_mul_mul_comm,
    origin_debt_q_eq hp' hi,quot]

theorem origin_debt_stem (hp : IsPrime p) (hi : 0< i) :
    originRawStem 0 p i = originDebtQ p i * K p i := by
  have hp' := Nat.zero_lt_of_lt hp.large
  apply Nat.eq_of_mul_eq_mul_right (origin_raw_clean_pos i 0)
  rw [origin_raw_stem_eq hp hi,origin_raw_zero_trunk (Nat.mul_pos hp' hi),origin_raw_zero_product,
    ←origin_debt_trunk (Nat.mul_pos hp' hi),←origin_debt_eq hi,Nat.mul_mul_mul_comm,
    origin_debt_q_eq hp' hi,pitch hp.large hi]

end A211384Rounding
#print axioms A211384Rounding.origin_debt_column
#print axioms A211384Rounding.origin_debt_stem
