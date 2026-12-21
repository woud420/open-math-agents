import A211384Track22FiniteGreedyOriginAssignHigh

/-!
# Every assigned multiplier gain on another prime layer has a precise residual price
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

variable {l : Finset Nat}

def originLowerBill (p z : Nat) (l : Finset Nat) :=
  ∏ u∈l,originResidualStep p z u
def originUpperBill (p z : Nat) (l : Finset Nat) :=
  ∏ u∈l,originResidualStep p (p*z) (p*u)

theorem origin_account_lift (hp : IsPrime p) (hz : 0<z)
    (hu : u∈originAssignSet p z) : p*u∈originAssignSet p (p*z) := by
  have hp' := Nat.zero_lt_of_lt hp.large
  rw [originAssignSet,origin_double_rows hp hz]
  exact Finset.mem_erase.mpr ⟨fun h=>(Finset.mem_erase.mp hu).1 (Nat.mul_left_cancel hp' h),
    Finset.mem_image.mpr ⟨u,(Finset.mem_erase.mp hu).2,rfl⟩⟩

theorem origin_lower_bill_eq (hp : IsPrime p) (hz : 0<z) (hl : l⊆originAssignSet p z) :
    originLowerBill p z l*(∏ u∈l,originAccount p z u)=∏ u∈l,originRawLow 0 p u := by
  rw [originLowerBill,←Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl (fun _ hu=>origin_residual_step hp hz (hl hu))

theorem origin_upper_bill_eq (hp : IsPrime p) (hz : 0<z) (hl : l⊆originAssignSet p z) :
    originUpperBill p z l*(∏ u∈l,originUpperAccount p z u)=∏ u∈l,originRawHigh 0 p u := by
  rw [originUpperBill,←Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl (fun _ hu=>origin_residual_step hp
    (Nat.mul_pos (Nat.zero_lt_of_lt hp.large) hz) (origin_account_lift hp hz (hl hu)))

theorem origin_account_total_bill (hp : IsPrime p) (hz : 0<z) :
    originLowerBill p z (originAssignSet p z)=originDebtQ p z ∧
      originUpperBill p z (originAssignSet p z)=originDebtQ p (p*z) := by
  have hp' := Nat.zero_lt_of_lt hp.large
  have ht := Nat.mul_pos hp' hz
  have h₁ := origin_lower_bill_eq hp hz (Finset.Subset.refl _)
  have h₂ := origin_upper_bill_eq hp hz (Finset.Subset.refl _)
  rw [origin_account_k hp hz] at h₁
  rw [originAssignSet,←origin_board_all hp hz,origin_account_upper hp hz,
    origin_board_all hp hz,←origin_raw_parallel_stem hp hz,origin_debt_stem hp ht] at h₂
  exact ⟨Nat.eq_of_mul_eq_mul_right (pitch_pos hp.large hz)
    (h₁.trans (origin_debt_stem hp hz)),Nat.eq_of_mul_eq_mul_right (pitch_pos hp.large ht) h₂⟩

end A211384Rounding
#print axioms A211384Rounding.origin_account_total_bill
#print axioms A211384Rounding.origin_upper_bill_eq
