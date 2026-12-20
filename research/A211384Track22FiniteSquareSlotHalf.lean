import A211384Track22FiniteSquareSlotRisk

/-!
# A quantitative near-halving or an eightfold jump

No size assumption on either updated quotient or their gcd is needed.
-/
namespace A211384Rounding

variable {p q z y : ℕ}

def NearHalf (p q z y : ℕ) :=
  slots p q z=1 ∧ multiplier (p*q*z)=1 ∧
  Q p z≤2*Q p (q*z) ∧ 2*Q p (q*z)*y<Q p z*(a (z-1)+2)

theorem Crossing.slot_risk_half (h : Crossing p q z) (hr : SlotRisk p q z y) :
    NearHalf p q z y ∨ 8*y<a z := by
  have hp := h.hp
  have hq := h.hq
  have hz := h.hz
  have hb := top_bound hp hq hz h.drop
  have ha := h.joint_half
  rcases hr with ⟨hj,hm,ht⟩ | hi
  · left
    have he := h.loss_slots
    rw [hj,hm,Nat.one_mul] at he
    refine ⟨hj,hm,he,?_⟩
    have hd : 0<deleted p q z :=
      Nat.pos_of_mul_pos_right (b:=H p q z) (by
        rw [delete_quot hp hq (by omega)]
        exact q_pos (by omega) (Nat.mul_pos (by omega) (by omega)))
    have hu := Nat.mul_lt_mul_of_pos_left ht hd
    have hv := Nat.mul_le_mul_left (deleted p q z) (Nat.mul_le_mul_right y (Nat.mul_le_mul_left 2 hb))
    have he : deleted p q z*G p q z=Q p z := residual_mul ..
    rw [←delete_quot hp hq (by omega),←he]
    linarith
  right
  apply Nat.lt_of_mul_lt_mul_left (a:=2*T p q z^2)
  have := Nat.mul_le_mul_right (a z) (Nat.mul_le_mul ha hb)
  linarith

theorem Peak.near_half (h : Peak p q z) (hz : 27≤z)
    (hs : (test p q z).oneSided (a (z-1)+2))
    (hf : (test p q z).fits (a (z-1)+2)) :
    NearHalf p q z (a (z-1)-1) ∨ 8*(a (z-1)-1)<a z :=
  (h.crossing (by omega)).slot_risk_half (h.all_risk hz hs hf)

theorem Peak.near_half_binary (h : Peak 2 q z) (hz : 27≤z)
    (hs : (test 2 q z).oneSided (a (z-1)+2))
    (hf : (test 2 q z).fits (a (z-1)+2)) :
    NearHalf 2 q z (a (z-1)) ∨ 8*a (z-1)<a z :=
  (h.crossing (by omega)).slot_risk_half (h.risk hz hs hf (positive (by omega)) (h.row_paid hz))

theorem NearHalf.exact (h : NearHalf p q z y)
    {b : ℕ} (hb : a (z-1)+2≤y+b) (hs : b*residual (Q p z) (Q p (q*z))≤y) :
    Q p z=2*Q p (q*z) := by
  obtain ⟨_,_,he,hi⟩ := h
  apply Nat.le_antisymm he
  apply Nat.le_of_not_lt
  intro ht
  have hd : Nat.gcd (Q p z) (Q p (q*z)) ∣ 2*Q p (q*z)-Q p z :=
    Nat.dvd_sub (Nat.dvd_mul_left_of_dvd (Nat.gcd_dvd_right ..) _) (Nat.gcd_dvd_left ..)
  have hh := Nat.mul_le_mul_right y (Nat.le_of_dvd (Nat.sub_pos_of_lt ht) hd)
  rw [Nat.sub_mul] at hh
  have hv := Nat.mul_le_mul_right (Nat.gcd (Q p z) (Q p (q*z))) hs
  rw [Nat.mul_assoc,residual_mul] at hv
  have := Nat.mul_le_mul_left (Q p z) hb
  have := Nat.sub_add_cancel (Nat.mul_le_mul_right y he)
  linarith

end A211384Rounding
#print axioms A211384Rounding.Peak.near_half
#print axioms A211384Rounding.Peak.near_half_binary
#print axioms A211384Rounding.NearHalf.exact
