import A211384Track22FiniteGreedyOriginFamily

/-!
# High excess at each row after all other rows are available
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

variable {l : Finset Nat}

theorem OriginFamily.bid (h : OriginFamily p q z d k m l)
    (hp : 0<p) (hq : 0<q) (hz : 0<z) (hi : i∈l) :
    k*originReturn p q z i l<originBid p q z d i l := by
  have he := h.prior _ (Finset.erase_ssubset hi)
  have hg := h.fails
  have hi' := ((prime_rows_iff hz).mp (h.rows hi)).1.1
  have hh := origin_foot_pos hp hq hz hi'
  have h₀ : originFloor p q z d l=originBid p q z d i l*originFloor p q z d (l.erase i) := by
    rw [originBid,originBill,residual_cancel hh,rise_residual_lcm
      (Nat.pos_of_dvd_of_pos (residual_dvd ..) hh)]
    conv_lhs => rw [←Finset.insert_erase hi]
    exact Finset.lcm_insert ..
  have h₁ : riseFloor p q z l=originReturn p q z i l*riseFloor p q z (l.erase i) := by
    conv_lhs => rw [←Finset.insert_erase hi]
    exact rise_insert_lcm hp hq hi'
  rw [h₀,h₁,←Finset.card_erase_add_one hi,Nat.pow_succ] at hg
  apply Nat.lt_of_mul_lt_mul_right (a:=originFloor p q z d (l.erase i))
  exact lt_of_le_of_lt (Nat.mul_le_mul_left _ he) (lt_of_eq_of_lt (by ac_rfl) hg)

theorem OriginFamily.bid_large (h : OriginFamily p q z d k m l)
    (hp : 0<p) (hq : 0<q) (hz : 0<z) (hi : i∈l) :
    k<originBid p q z d i l := by
  have h₀ := rise_num_pos hp hq ((prime_rows_iff hz).mp (h.rows hi)).1.1
  exact lt_of_le_of_lt (Nat.le_mul_of_pos_right _ (Nat.pos_of_dvd_of_pos
    (residual_dvd ..) h₀)) (h.bid hp hq hz hi)

theorem OriginFamily.mark (h : OriginFamily p q z d k m l)
    (hp : 0<p) (hq : 0<q) (hz : 0<z) (hi : i∈l) :
    ∃ t n, IsPrime t ∧ 0<n ∧ t^n∣originFoot p q z i ∧
      ¬t^n∣originBill p q z d i l := by
  have hv := (prime_rows_iff hz).mp (h.rows hi)
  have hu := origin_foot_pos hp hq hz hv.1.1
  have hh := h.bid_large hp hq hz hi
  have hk := h.rate
  have he : ¬originFoot p q z i∣originBill p q z d i l := by
    intro ht
    rw [originBid,rise_unit hu ht] at hh
    omega
  exact corner_factor hu (Nat.pos_of_ne_zero fun h₀=>he (by rw [h₀];exact Nat.dvd_zero _)) he

end A211384Rounding
#print axioms A211384Rounding.OriginFamily.bid
#print axioms A211384Rounding.OriginFamily.bid_large
#print axioms A211384Rounding.OriginFamily.mark
