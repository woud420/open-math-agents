import A211384Track22FiniteCofacePairEnd

/-!
# An exact product and its bound by the earlier greedy multipliers
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

def pairBudget (r s x : Nat) := ∏ i ∈ facePrefix x x, multiplier (s*r*i)

theorem pair_inputs_eq (hr : IsPrime r) (hs : IsPrime s) (hx : 0<x) :
    pairInputs r s x x=C r s x := by
  have hr' := Nat.zero_lt_of_lt hr.large
  have hs' := Nat.zero_lt_of_lt hs.large
  apply Nat.eq_of_mul_eq_mul_right (pair_pos hr' hs' hx)
  rw [pair_inputs_mul hr' hs' hx,pair_before_full hr hs hx,face_pair_mul hr.large hs.large hx]

theorem pair_budget_dvd (hr : IsPrime r) (hs : IsPrime s) (hx : 0<x) :
    C r s x ∣ pairBudget r s x := by
  rw [←pair_inputs_eq hr hs hx]
  unfold pairInputs pairBudget
  apply Finset.prod_dvd_prod_of_dvd
  intro i hi
  exact pair_input_charge hr hs hx ((face_mem hx).mp hi).1

theorem pair_budget_pos (hr : IsPrime r) (hs : IsPrime s) (hx : 0<x) :
    0<pairBudget r s x := by
  have h := Nat.mul_pos (Nat.zero_lt_of_lt hs.large) (Nat.zero_lt_of_lt hr.large)
  exact Finset.prod_pos fun _ hi=>mul_pos_of_step (Nat.mul_pos h ((face_mem hx).mp hi).1.1)

theorem pair_budget_le (hr : IsPrime r) (hs : IsPrime s) (hx : 0<x) :
    C r s x ≤ pairBudget r s x :=
  Nat.le_of_dvd (pair_budget_pos hr hs hx) (pair_budget_dvd hr hs hx)

end A211384Rounding
#print axioms A211384Rounding.pair_inputs_eq
#print axioms A211384Rounding.pair_budget_dvd
#print axioms A211384Rounding.pair_budget_pos
#print axioms A211384Rounding.pair_budget_le
