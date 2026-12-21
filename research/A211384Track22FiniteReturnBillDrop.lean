import A211384Track22FiniteReturnBillTerms

/-!
# How an increase in the number of slots strengthens the joint drop requirement
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem ReturnTerms.lower (h : ReturnTerms p q z) (hc : Crossing p q z) :
    Q p z*Q q (z-1)+Q q z*Q p (z-1)<Q p (z-1)*Q q (z-1) := by
  exact Nat.lt_of_mul_lt_mul_left
    (Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ hc.joint_half) h)

theorem ReturnTerms.left (h : ReturnTerms p q z) (hc : Crossing p q z) :
    Q p z<Q p (z-1) := Nat.lt_of_mul_lt_mul_right
      (Nat.lt_of_le_of_lt (Nat.le_add_right ..) (h.lower hc))

theorem ReturnTerms.drop (h : ReturnTerms p q z) (hc : Crossing p q z) :
    2*Q p z<Q p (z-1) ∨ 2*Q q z<Q q (z-1) := by
  by_contra! hn
  have := Nat.mul_le_mul_right (Q q (z-1)) hn.1
  have := Nat.mul_le_mul_left (Q p (z-1)) hn.2
  linarith [h.lower hc]

theorem ReturnTerms.margin (h : ReturnTerms p q z) (hc : Crossing p q z) :
    Q q z*Q p z<(Q p (z-1)-Q p z)*(Q q (z-1)-Q q z) := by
  have hh := h.lower hc
  have hv := Nat.mul_le_mul_left (Q p (z-1)) (show Q q z≤Q q (z-1) by
    apply Nat.le_of_lt
    apply Nat.lt_of_mul_lt_mul_right (a:=Q p (z-1))
    rw [Nat.mul_comm (Q q (z-1))]
    omega)
  have he := Nat.sub_add_cancel hv
  rw [Nat.sub_mul,Nat.mul_sub,Nat.mul_sub]
  have he' := Nat.sub_add_cancel (Nat.mul_le_mul_left (Q p z)
    (by exact Nat.le_of_lt (Nat.lt_of_mul_lt_mul_left
      (Nat.lt_of_le_of_lt (by rw [Nat.mul_comm];exact Nat.le_add_left ..) hh)) :
       Q q z≤Q q (z-1)))
  rw [Nat.mul_comm (Q q z)] at hh ⊢
  omega

theorem ReturnTerms.slot (h : ReturnTerms p q z) (hc : Crossing p q z) :
    2*slots p q z*(Q p z*Q q (z-1)+Q q z*Q p (z-1)) <
      (slots p q z+1)*(Q p (z-1)*Q q (z-1)) := by
  apply Nat.lt_of_mul_lt_mul_right (a:=C p q z)
  rw [Nat.mul_right_comm _ _ (C ..),Nat.mul_assoc 2,Nat.mul_right_comm (slots .. + 1)]
  have hz := hc.hz
  have hh : 0<C p q z := by
    apply Nat.pos_of_mul_pos_right (b:=L p q z)
    rw [C,Nat.div_mul_cancel (pair_mod hc.hp hc.hq (by omega))]
    exact modulus_pos _
  have ht : G p q z≤(slots p q z+1)*C p q z := by
    have he := (after_spec (u:=G p q z-1) hh).1
    unfold afterGrid roundTo at he
    rw [Nat.succ_mul,slots]
    omega
  exact Nat.lt_of_lt_of_le h (Nat.mul_le_mul_right _ ht)

end A211384Rounding
#print axioms A211384Rounding.ReturnTerms.lower
#print axioms A211384Rounding.ReturnTerms.left
#print axioms A211384Rounding.ReturnTerms.drop
#print axioms A211384Rounding.ReturnTerms.margin
#print axioms A211384Rounding.ReturnTerms.slot
