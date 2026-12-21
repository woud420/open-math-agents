import A211384Track22FiniteReturnBillCost

/-!
# A strict square constraint and an absolute additive gap at any funded side
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem ReturnTerms.weight (h : ReturnTerms p q z) (hc : Crossing p q z)
    (hk : 0<k) (hb : k*a z≤Q p (q*z)*a (z-1)) :
    k*Q p (z-1)^2<(Q p (z-1)-Q p z)*Q p (q*z)^2 := by
  have ha := Nat.mul_lt_mul_of_pos_left (h.cost hc) hk
  have hr := Nat.mul_le_mul_left ((Q p (z-1)-Q p z)*Q p (q*z)) hb
  apply Nat.lt_of_mul_lt_mul_right (a:=a (z-1))
  rw [Nat.pow_two (Q p (q*z))]
  exact Nat.lt_of_le_of_lt (Nat.le_of_eq (by ac_rfl))
    (Nat.lt_of_lt_of_le ha (Nat.le_trans (Nat.le_of_eq (by ac_rfl))
      (Nat.le_trans hr (Nat.le_of_eq (by ac_rfl)))))

theorem ReturnTerms.gap (h : ReturnTerms p q z) (hc : Crossing p q z)
    (hk : 0<k) (hb : k*a z≤Q p (q*z)*a (z-1)) :
    k+Q p z<Q p (z-1) := by
  have ha := h.weight hc hk hb
  have ht := Nat.pow_le_pow_left (Nat.le_of_lt (Nat.lt_trans hc.drop (h.left hc))) 2
  have := Nat.lt_of_mul_lt_mul_right (Nat.lt_of_lt_of_le ha (Nat.mul_le_mul_left _ ht))
  omega

theorem ReturnTerms.scaled_gap (h : ReturnTerms p q z) (hc : Crossing p q z)
    (hk : 0<k) (hb : k*a z≤Q p (q*z)*a (z-1))
    (hm : m*Q p (q*z)≤Q p z) :
    k*m^2+Q p z<Q p (z-1) := by
  have ha := h.weight hc hk hb
  have ht := Nat.pow_le_pow_left (Nat.le_trans hm (Nat.le_of_lt (h.left hc))) 2
  rw [Nat.mul_pow] at ht
  have h₁ := Nat.lt_of_le_of_lt (Nat.mul_le_mul_left _ ht) ha
  rw [←Nat.mul_assoc] at h₁
  have := Nat.lt_of_mul_lt_mul_right h₁
  omega

theorem ReturnTerms.square (h : ReturnTerms p q z) (hc : Crossing p q z)
    (hk : 0<k) (hb : k*a z≤Q p (q*z)*a (z-1)) :
    k*Q p (z-1)<Q p (q*z)^2 := by
  have ha := h.weight hc hk hb
  rw [Nat.pow_two (Q p (z-1)),←Nat.mul_assoc] at ha
  exact Nat.lt_of_mul_lt_mul_right (Nat.lt_of_lt_of_le ha
    (Nat.le_trans (Nat.mul_le_mul_right _ (Nat.sub_le ..)) (Nat.le_of_eq (Nat.mul_comm ..))))

end A211384Rounding
#print axioms A211384Rounding.ReturnTerms.weight
#print axioms A211384Rounding.ReturnTerms.gap
#print axioms A211384Rounding.ReturnTerms.scaled_gap
#print axioms A211384Rounding.ReturnTerms.square
