import A211384Track22FiniteCofaceFlow

/-!
# Cancelling the common part of the two increments
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem face_debit_pos (hp : 0<p) (hi : 0< i) :
    0<faceDebit p q z i :=
  Nat.gcd_pos_of_pos_left _ (face_input_pos hp hi)

theorem face_credit_pos (hp : 0<p) (hq : 0<q) (hi : 0< i) :
    0<faceCredit p q z i :=
  Nat.pos_of_dvd_of_pos (residual_dvd ..) (positive (Nat.mul_pos (Nat.mul_pos hq hp) hi))

theorem face_unpaid (hp : 0<p) (hq : 0<q) (hz : 0<z) (hi : CornerIndex z i) :
    faceCredit p q z i*residual (faceInput p z i) (faceRatio p q z i)=faceOutput p q z i := by
  have hv := positive (Nat.mul_pos hp hi.1)
  have hw := positive (Nat.mul_pos (Nat.mul_pos hq hp) hi.1)
  rw [face_debit hp hq hz hi.1,face_output_eq hp hq hz hi,faceCredit]
  apply corner_cancel hw
  · exact corner_restrict hv hw (divides (show p*i∣q*p*i by
      rw [Nat.mul_assoc];exact Nat.dvd_mul_left ..)) (Nat.dvd_refl _)
  exact rise_residual_lcm hv

theorem face_rate (hp : 0<p) (hq : 0<q) (hz : 0<z) (hi : CornerIndex z i) :
    faceRatio p q z (i+1)*faceDebit p q z i=faceRatio p q z i*faceCredit p q z i := by
  have hx := face_input_pos (z:=z) hp hi.1
  have hn := Nat.pos_of_dvd_of_pos
    (residual_dvd (faceInput p z i) (faceRatio p q z i)) hx
  apply Nat.eq_of_mul_eq_mul_right hn
  rw [Nat.mul_assoc (faceRatio p q z i),face_unpaid hp hq hz hi,Nat.mul_assoc,
    Nat.mul_comm (faceDebit ..),faceDebit,residual_mul,face_change hp hq hz hi]

theorem face_credit_div (hp : 0<p) (hq : 0<q) (hi : CornerIndex z i) :
    faceCredit p q z i∣Q q (p*i) := by
  apply (residual_spec (positive (Nat.mul_pos (Nat.mul_pos hq hp) hi.1))).mpr
  rw [Nat.mul_assoc q p,←quot q (p*i)]
  exact Nat.mul_dvd_mul_left _ (Nat.dvd_lcm_left ..)

end A211384Rounding
#print axioms A211384Rounding.face_debit_pos
#print axioms A211384Rounding.face_credit_pos
#print axioms A211384Rounding.face_unpaid
#print axioms A211384Rounding.face_rate
#print axioms A211384Rounding.face_credit_div
