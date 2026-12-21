import A211384Track22FiniteGreedyOriginAssignResult

/-!
# The assignment recovers the exact upper modulus quotient even when the upper multiplier is large
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem origin_account_k (hp : IsPrime p) (hz : 0<z) :
    (∏ u∈originAssignSet p z,originAccount p z u) = K p z := by
  have hp' := Nat.zero_lt_of_lt hp.large
  rw [originAccount,origin_assign_all (fun _ hu=>origin_active_pos hp' hu)]
  apply Nat.dvd_antisymm
  · apply Finset.lcm_dvd
    intro u hu
    have hv := (Finset.mem_erase.mp hu).2
    have hd := ((origin_rows_iff hz).mp hv).1
    have hl := Nat.lt_of_le_of_ne (Nat.le_of_dvd hz hd) (Finset.mem_erase.mp hu).1
    rw [cofaceFree,residual_spec (positive (Nat.mul_pos hp' (origin_rows_pos hv))),pitch hp.large hz]
    exact (part_spec ..).mp (Nat.dvd_refl _) _ (Nat.mul_pos hp' (origin_rows_pos hv))
      (Nat.mul_lt_mul_of_pos_left hl hp') (Nat.mul_dvd_mul_left _ hd)
  apply Nat.dvd_of_mul_dvd_mul_right (positive hz)
  rw [pitch hp.large hz]
  apply (part_spec ..).mpr
  intro v hv hl hd
  by_cases he : v∣z
  · exact Nat.dvd_mul_left_of_dvd (divides he) _
  have h₂ : p∣v := by
    by_contra h
    exact he ((hp.coprime_of_not_dvd h).symm.dvd_of_dvd_mul_left hd)
  obtain ⟨i,rfl⟩ := h₂
  have hi := Nat.lt_of_mul_lt_mul_left hl
  have hi' := Nat.dvd_of_mul_dvd_mul_left hp' hd
  have hw : i∈originAssignSet p z := by
    refine Finset.mem_erase.mpr ⟨hi.ne,(origin_rows_iff hz).mpr ⟨hi',?_⟩⟩
    exact fun h=>he (by rw [Nat.mul_comm];exact (Nat.dvd_div_iff_mul_dvd hi').mp h)
  exact (residual_spec (positive hv)).mp (Finset.dvd_lcm (f:=cofaceFree p z) hw)

def originUpperAccount (p z u : Nat) := originAccount p (p*z) (p*u)

theorem origin_account_upper (hp : IsPrime p) (hz : 0<z) :
    (∏ u∈originBoard p (originCaps p z),originUpperAccount p z u) = K p (p*z) := by
  have hp' := Nat.zero_lt_of_lt hp.large
  have hv : Function.Injective (fun j=>p*j) := fun _ _ he=>Nat.mul_left_cancel hp' he
  rw [←origin_account_k hp (Nat.mul_pos hp' hz),originAssignSet,
    origin_double_rows hp hz,←Finset.image_erase hv,Finset.prod_image hv.injOn,
    origin_board_all hp hz]
  rfl

end A211384Rounding
#print axioms A211384Rounding.origin_account_k
#print axioms A211384Rounding.origin_account_upper
