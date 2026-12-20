import A211384Track22FiniteReturnLogCharge

/-!
# An improved fourth power cutoff for jumps of size at most four
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem Peak.return_log_fourth (h : Peak 2 q z) (hz : 26≤z) (hb : 0<b)
    (hs : (test 2 q z).oneSided b) (hf : (test 2 q z).fits b)
    (hq : z^4≤q) (hd : 1<d) (hl : d≤z) (hj : a z≤4*a (z-1)) :
    Q 2 d*Q z q≤a q := by
  have hr : z<q := Nat.lt_of_lt_of_le
    (by simpa using Nat.pow_lt_pow_right (by omega : 1<z) (by decide : 1<4)) hq
  obtain ⟨i,hi,hi',ht,hu,hp,_⟩ := h.return_log_max hz hb hs hf hd hl
  obtain ⟨m,hm,hw⟩ := h.return_log_price hz hb hs hf hr
  have hk := h.return_log_growth hz (k:=3) hq hi hi' (by decide)
  have hh := pack_ceiling_price hz (by decide : 0<1) (by rw [Nat.one_mul];exact hj :
    1*a z≤4*a (z-1))
  rw [Nat.mul_comm _ 4] at hh
  have hv := Nat.pow_le_pow_left (by omega : packCeiling z≤2*Q 2 i) m
  rw [Nat.mul_pow] at hv
  have ha := Nat.pow_le_pow_left (by omega : 2^5≤Q 2 i) (3*Nat.log 2 z-2-m)
  rw [←Nat.pow_mul] at ha
  have hy := Nat.le_trans (Nat.pow_le_pow_right (by decide : 0<2)
    (by omega : m≤5*(3*Nat.log 2 z-2-m))) ha
  have hy' := Nat.mul_le_mul ht (Nat.le_trans hw
    (Nat.le_trans hv (Nat.mul_le_mul_right _ hy)))
  rw [←Nat.pow_add,←Nat.pow_succ',Nat.succ_eq_add_one] at hy'
  exact Nat.le_trans hy' (Nat.le_trans (Nat.pow_le_pow_right (by omega : 0<Q 2 i)
    (by omega : 3*Nat.log 2 z-2-m+m+1≤3*Nat.log 2 z-1)) hk)

theorem Peak.return_pack_price (h : Peak 2 q z) (hz : 26≤z) (hb : 0<b)
    (hs : (test 2 q z).oneSided b) (hf : (test 2 q z).fits b)
    (hq : z^6≤q ∨ z^4≤q ∧ a z≤4*a (z-1)) (hd : 1<d) (hl : d≤z) :
    Q 2 d*Q z q≤a q := by
  rcases hq with hq | ⟨hq,hj⟩
  · have hm := Nat.pow_le_pow_right (q_pos (by decide : 0<2)
      (by omega : 0<d)) (by decide : 1≤3)
    rw [Nat.pow_one] at hm
    exact Nat.le_trans (Nat.mul_le_mul_right _ hm) (h.return_log_sixth hz hb hs hf hq hd hl)
  exact h.return_log_fourth hz hb hs hf hq hd hl hj

theorem Peak.return_pack_tie (h : Peak 2 q z) (hz : 26≤z) (hb : 0<b)
    (hs : (test 2 q z).oneSided b) (hf : (test 2 q z).fits b)
    (he : Q 2 (z-1)≤Q 2 z)
    (hq : z^6≤q ∨ z^4≤q ∧ a z≤4*a (z-1)) :
    2∣z ∧ 0<tieGap q z ∧ Q 2 z*tieGap q z≤Q 2 q ∧
      2*tieGap q z*a (z-1)<a z := by
  have hr : z<q := Nat.lt_of_lt_of_le
    (by simpa using Nat.pow_lt_pow_right (by omega : 1<z) (by decide : 1<4))
    (hq.elim (fun hh=>Nat.le_trans (Nat.pow_le_pow_right (by omega) (by decide : 4≤6)) hh) And.left)
  exact h.tie_price hz hb hs hf he hr
    (h.return_pack_price hz hb hs hf hq (by omega) (Nat.le_refl _))

end A211384Rounding
#print axioms A211384Rounding.Peak.return_log_fourth
#print axioms A211384Rounding.Peak.return_pack_price
#print axioms A211384Rounding.Peak.return_pack_tie
