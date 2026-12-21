import A211384Track22FiniteReturnBillTight
import A211384Track22OriginEqual

/-!
# The exact rise required when either quotient is near its preceding value
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem ReturnTerms.charge (h : ReturnTerms p q z) (hc : Crossing p q z) :
    2*T p q z*Q p (z-1)^2*a (z-1) <
      (G p q z*Q p (z-1)-2*T p q z*Q p z)*Q p (q*z)*a z := by
  have hz := hc.hz
  have hq := hc.hq
  have hp := hc.hp
  have hu : 2*T p q z*Q q z*Q p (z-1) <
      (G p q z*Q p (z-1)-2*T p q z*Q p z)*Q q (z-1) := by
    rw [Nat.sub_mul,Nat.mul_assoc (2*T ..) (Q q z),Nat.mul_assoc (2*T ..) (Q p z),
      Nat.mul_assoc (G ..),Nat.mul_comm (Q q z)]
    unfold ReturnTerms at h
    rw [Nat.mul_add,Nat.mul_comm (Q q z)] at h
    omega
  apply Nat.lt_of_mul_lt_mul_right (a:=Q q z)
  have ht := Nat.mul_lt_mul_of_pos_right hu
    (Nat.mul_pos (q_pos (by omega : 0<p) (by omega : 0<z-1)) (positive (by omega : 0<z-1)))
  have hv := Nat.mul_le_mul_left (G p q z*Q p (z-1)-2*T p q z*Q p z) hc.before_product
  rw [Nat.pow_two]
  exact Nat.lt_of_le_of_lt (Nat.le_of_eq (by ac_rfl))
    (Nat.lt_of_lt_of_le ht (Nat.le_trans (Nat.le_of_eq (by ac_rfl))
      (Nat.le_trans hv (Nat.le_of_eq (by ac_rfl)))))

theorem ReturnTerms.cost (h : ReturnTerms p q z) (hc : Crossing p q z) :
    Q p (z-1)^2*a (z-1)<(Q p (z-1)-Q p z)*Q p (q*z)*a z := by
  have hu := Nat.mul_le_mul_right (Q p (z-1)) hc.joint_half
  have hv : G p q z*Q p (z-1)-2*T p q z*Q p z≤2*T p q z*(Q p (z-1)-Q p z) :=
    by rw [Nat.mul_sub];omega
  apply Nat.lt_of_mul_lt_mul_left (a:=2*T p q z)
  rw [←Nat.mul_assoc,←Nat.mul_assoc,←Nat.mul_assoc]
  exact Nat.lt_of_lt_of_le (h.charge hc) (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hv))

end A211384Rounding
#print axioms A211384Rounding.ReturnTerms.charge
#print axioms A211384Rounding.ReturnTerms.cost
