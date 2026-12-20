import A211384Track22FiniteCofaceRatio

/-!
# Change of the integer quotient when a divisor enters
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem face_input_eq (hp : 0<p) (hi : 0< i) :
    faceInput p z i=residual (a (p*i)) (faceBase p z i) := by
  rw [faceInput,cofaceFree,←residual_cancel (positive (Nat.mul_pos hp hi)),faceBase,
    Nat.mul_comm (a z)]

theorem face_output_eq (hp : 0<p) (hq : 0<q) (hz : 0<z) (hi : CornerIndex z i) :
    faceOutput p q z i=residual (a (q*p*i)) (faceTop p q z i) := by
  have hv := face_output_pos (z:=z) hp hq hi.1
  have hw := positive (Nat.mul_pos (Nat.mul_pos hq hp) hi.1)
  have hh : ∀ b, faceOutput p q z i∣b ↔ residual (a (q*p*i)) (faceTop p q z i)∣b := by
    intro b
    rw [faceOutput,residual_spec hv,coface_ask_spec hq hp hz hi.1 hi.2.2,
      residual_spec hw,faceTop,Nat.mul_assoc b]
  exact Nat.dvd_antisymm ((hh _).mpr (Nat.dvd_refl _)) ((hh _).mp (Nat.dvd_refl _))

theorem face_change (hp : 0<p) (hq : 0<q) (hz : 0<z) (hi : CornerIndex z i) :
    faceRatio p q z (i+1)*faceInput p z i=faceRatio p q z i*faceOutput p q z i := by
  obtain ⟨ha,hb⟩ := face_prefix_mul hp hq hz hi
  have ha' : faceInput p z i*faceBase p z i=faceBase p z (i+1) := by
    rw [faceBase,←Nat.mul_assoc,ha];rfl
  have hb' : faceOutput p q z i*faceTop p q z i=faceTop p q z (i+1) := by
    rw [faceTop,←Nat.mul_assoc,hb];rfl
  apply Nat.eq_of_mul_eq_mul_right (face_base_pos (n:=i) hp hz)
  rw [Nat.mul_assoc,ha',face_ratio_mul hp hq hz,Nat.mul_comm (faceRatio p q z i),
    Nat.mul_assoc,face_ratio_mul hp hq hz,hb']

theorem face_debit (hp : 0<p) (hq : 0<q) (hz : 0<z) (hi : 0< i) :
    residual (faceInput p z i) (faceRatio p q z i)=residual (a (p*i)) (faceTop p q z i) := by
  rw [face_input_eq hp hi,←residual_cancel (positive (Nat.mul_pos hp hi)),
    Nat.mul_comm (faceBase ..),face_ratio_mul hp hq hz]

end A211384Rounding
#print axioms A211384Rounding.face_input_eq
#print axioms A211384Rounding.face_output_eq
#print axioms A211384Rounding.face_change
#print axioms A211384Rounding.face_debit
