import A211384Track22FiniteGreedyOriginAssignContest

/-!
# A single lower overlap factor controls every loss from assigning levels to earlier rows
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

variable {l : Finset Nat}

def originResidualStep (p z u : Nat) := originRawLow 0 p u/originAccount p z u

theorem origin_account_raw (hp : IsPrime p) (hz : 0<z) (hu : u∈originAssignSet p z) :
    originAccount p z u∣originRawLow 0 p u := by
  have hx := origin_rows_pos (Finset.mem_erase.mp hu).2
  rw [originRawLow,origin_raw_zero (Nat.mul_pos (Nat.zero_lt_of_lt hp.large) hx)]
  exact origin_account_step hp hz hu

theorem origin_residual_step (hp : IsPrime p) (hz : 0<z) (hu : u∈originAssignSet p z) :
    originResidualStep p z u * originAccount p z u=originRawLow 0 p u :=
  Nat.div_mul_cancel (origin_account_raw hp hz hu)

theorem origin_residual_all (hp : IsPrime p) (hz : 1<z)
    (ha : a z=modulus z) (hb : a (p*z)=modulus (p*z)) :
    (∏ u∈originAssignSet p z,originResidualStep p z u) = originDebtQ p z := by
  have hp' := Nat.zero_lt_of_lt hp.large
  have hz' := Nat.zero_lt_of_lt hz
  apply Nat.eq_of_mul_eq_mul_right (q_pos hp' hz')
  have hv := origin_account_total hp hz ha hb
  rw [origin_board_all hp hz'] at hv
  change (∏ u∈originAssignSet p z,originAccount p z u)=Q p z at hv
  have hh : originRawStem 0 p z=originDebtQ p z*Q p z := by
    rw [origin_debt_stem hp hz',Q,K,hb]
  rw [←hh,←hv,←Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl (fun _ hu=>origin_residual_step hp hz' hu)

theorem origin_account_limit (hp : IsPrime p) (hz : 1<z)
    (ha : a z=modulus z) (hb : a (p*z)=modulus (p*z)) (hl : l⊆originAssignSet p z) :
    (∏ u∈l,originRawLow 0 p u)≤originDebtQ p z*(∏ u∈l,originAccount p z u) := by
  have hp' := Nat.zero_lt_of_lt hp.large
  apply Nat.le_of_dvd (Nat.mul_pos (origin_debt_q_pos hp' (Nat.zero_lt_of_lt hz))
    (Finset.prod_pos (fun _ hu=>origin_assign_pos (origin_active_pos hp' (hl hu)) _)))
  rw [←origin_residual_all hp hz ha hb]
  apply Nat.dvd_trans _ (Nat.mul_dvd_mul_right (Finset.prod_dvd_prod_of_subset _ _ _ hl) _)
  rw [←Finset.prod_mul_distrib]
  exact dvd_of_eq (Finset.prod_congr rfl (fun _ hu=>(origin_residual_step hp
    (Nat.zero_lt_of_lt hz) (hl hu)).symm))

end A211384Rounding
#print axioms A211384Rounding.origin_account_limit
#print axioms A211384Rounding.origin_residual_all
