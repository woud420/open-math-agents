import A211384Track22FiniteGreedyOriginAssignStep

/-!
# The assigned products recover all of the exact lower quotient and are bounded on every row
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem origin_account_div (hp : IsPrime p) (hz : 0<z) (hi : i∈originCaps p z) :
    (∏ u∈originRows p i,originAccount p z u)∣cofaceFree p z i := by
  have hp' := Nat.zero_lt_of_lt hp.large
  have hv := ((origin_caps_iff hz).mp hi).1.1
  apply Nat.dvd_trans (origin_assign_subset (origin_active_child hp hz hi)
    (fun _ hu=>origin_active_pos hp' hu))
  apply Finset.lcm_dvd
  intro u hu
  exact corner_restrict (positive (Nat.mul_pos hp' (origin_rows_pos hu)))
    (positive (Nat.mul_pos hp' hv.1))
    (divides (Nat.mul_dvd_mul_left _ ((origin_rows_iff hv.1).mp hu).1)) (Nat.dvd_refl _)

theorem origin_account_total (hp : IsPrime p) (hz : 1<z)
    (ha : a z=modulus z) (hb : a (p*z)=modulus (p*z)) :
    (∏ u∈originBoard p (originCaps p z),originAccount p z u) = Q p z := by
  have hz' := Nat.zero_lt_of_lt hz
  have hp' := Nat.zero_lt_of_lt hp.large
  rw [origin_board_all hp hz']
  change (∏ u∈originAssignSet p z,originAssign (originAssignSet p z) (cofaceFree p z) u)=_
  rw [origin_assign_all (fun _ hu=>origin_active_pos hp' hu)]
  apply Nat.dvd_antisymm
  · apply Finset.lcm_dvd
    intro u hu
    exact coface_free_dvd hp' hz' ((origin_rows_iff hz').mp (Finset.mem_erase.mp hu).2).1
  rw [face_old_exact hp hz ha hb,origin_caps_forget hp' hz']
  apply Finset.lcm_dvd
  intro i hi
  have hv := ((origin_caps_iff hz').mp hi).1.1
  exact Finset.dvd_lcm (origin_active_child hp hz' hi (origin_rows_self hp.large hv.1))

theorem Peak.origin_account_ratio (h : Peak p p z) (hn : ¬Nat.Prime z)
    (hi : i∈originCaps p z) :
    OriginRatio (originAccount p z) (originRawHigh 0 p) (originRows p i) 1 := by
  have hp := h.pair.left
  have hp' := Nat.zero_lt_of_lt hp.large
  have hz := Nat.zero_lt_of_lt h.base
  have hv := ((origin_caps_iff hz).mp hi).1
  have hx := rise_cut_large h.base (fun h=>hn (prime_iff.mp h)) hv
  have hu := h.before p p i h.pair hx (Nat.mul_lt_mul_of_pos_left hv.1.2.1 (Nat.mul_pos hp' hp'))
  have hh : cofaceFree p z i∣Q p i := by
    rw [←hv.1.complement.2.2,coface_free_eq hp' hv.1.1]
    exact residual_dvd ..
  apply le_trans (Nat.le_of_dvd (q_pos hp' hv.1.1) (Nat.dvd_trans (origin_account_div hp hz hi) hh))
  apply le_trans hu
  rw [Nat.one_mul,←origin_raw_parallel_product hp hv.1.1,
    origin_debt_column hp (Nat.mul_pos hp' hv.1.1)]
  exact Nat.le_mul_of_pos_left _ (origin_debt_q_pos hp' (Nat.mul_pos hp' hv.1.1))

end A211384Rounding
#print axioms A211384Rounding.origin_account_total
#print axioms A211384Rounding.Peak.origin_account_ratio
