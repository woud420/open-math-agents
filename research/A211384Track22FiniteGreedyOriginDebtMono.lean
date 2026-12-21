import A211384Track22FiniteGreedyOriginDebt

/-!
# Monotonicity and exact overlap formulae for accumulated excess multiplicities
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem origin_debt_mono (hi : 0< i) (hd : x∣i) : originDebt x∣originDebt i := by
  have hx := Nat.pos_of_dvd_of_pos hd hi
  have hv := (residual_spec (positive hi)).mp (origin_mult_interval hi hd)
  apply Nat.dvd_of_mul_dvd_mul_right (positive hi)
  rw [origin_debt_eq hi]
  have hu := Nat.mul_dvd_mul_left (originDebt x) hv
  rw [Nat.mul_left_comm,origin_debt_eq hx] at hu
  rw [originMult,Finset.prod_sdiff (Nat.divisors_subset_of_dvd hi.ne' hd)] at hu
  exact hu

theorem origin_debt_jump (hi : 0< i) (hd : x∣i) :
    (originDebt i / originDebt x) * residual (a i) (a x) =
      ∏ j∈i.divisors \ x.divisors,multiplier j := by
  have hx := Nat.pos_of_dvd_of_pos hd hi
  apply Nat.eq_of_mul_eq_mul_right (origin_mult_pos x)
  rw [show (∏ j∈i.divisors \ x.divisors,multiplier j)*originMult x=originMult i from
    Finset.prod_sdiff (Nat.divisors_subset_of_dvd hi.ne' hd)]
  rw [←origin_debt_eq hx,←origin_debt_eq hi,Nat.mul_mul_mul_comm,
    Nat.div_mul_cancel (origin_debt_mono hi hd),rise_residual_lcm (positive hi),
    Nat.lcm_eq_left (divides hd)]

end A211384Rounding
#print axioms A211384Rounding.origin_debt_jump
#print axioms A211384Rounding.origin_debt_mono
