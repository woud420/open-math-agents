import A211384Track22FiniteReturnBillRate

/-!
# Both terms force a gap on either side, independently of the number of slots
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem ReturnTerms.rate (h : ReturnTerms p q z) (hc : Crossing p q z)
    (hi : k*a z≤Q p (z-1)*a (z-1)) (hk : 0<k) :
    k*Q p (z-1)<(Q p (z-1)-Q p z)*Q p (q*z) ∧
    2*(k*Q p (z-1))<(Q p (z-1)-2*Q p (q*z))*Q p z := by
  have hz := hc.hz
  have ht : 2*T p q z*Q p (z-1)^2*a (z-1)*k<
      (G p q z*Q p (z-1)-2*T p q z*Q p z)*Q p (q*z)*(Q p (z-1)*a (z-1)) :=
    Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right (h.charge hc) hk)
      (by rw [Nat.mul_assoc _ (a z),Nat.mul_comm (a z) k];exact Nat.mul_le_mul_left _ hi)
  have hh : 2*T p q z*(k*Q p (z-1))<
      (G p q z*Q p (z-1)-2*T p q z*Q p z)*Q p (q*z) := by
    rw [Nat.pow_two] at ht
    apply Nat.lt_of_mul_lt_mul_right (a:=Q p (z-1)*a (z-1))
    exact Nat.lt_of_le_of_lt (Nat.le_of_eq (by ac_rfl)) ht
  constructor
  · apply Nat.lt_of_mul_lt_mul_left (a:=2*T p q z)
    rw [←Nat.mul_assoc (2*T ..) _ (Q p (q*z)),Nat.mul_sub]
    exact Nat.lt_of_lt_of_le hh (Nat.mul_le_mul_right _
      (Nat.sub_le_sub_right (Nat.mul_le_mul_right _ hc.joint_half) _))
  have he : G p q z*Q p (q*z)≤T p q z*Q p z := by
    rw [←delete_quot hc.hp hc.hq (by omega),←Nat.mul_assoc,
      Nat.mul_comm (G ..) (deleted ..),G,deleted,residual_mul,Nat.mul_comm (Q p z)]
    exact Nat.mul_le_mul_right _ (top_bound hc.hp hc.hq hc.hz hc.drop)
  apply Nat.lt_of_mul_lt_mul_left (a:=T p q z)
  rw [Nat.mul_left_comm (T ..) 2,←Nat.mul_assoc]
  refine Nat.lt_of_lt_of_le hh ?_
  rw [Nat.sub_mul,Nat.sub_mul,Nat.mul_sub]
  rw [show 2*T p q z*Q p z*Q p (q*z)=T p q z*(2*Q p (q*z)*Q p z) by ac_rfl]
  exact Nat.sub_le_sub_right (Nat.le_trans (Nat.le_of_eq (by ac_rfl))
    (Nat.le_trans (Nat.mul_le_mul_right (Q p (z-1)) he) (Nat.le_of_eq (by ac_rfl)))) _

end A211384Rounding
#print axioms A211384Rounding.ReturnTerms.rate
