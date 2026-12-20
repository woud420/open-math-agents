import A211384Track22FiniteCofacePrefix

/-!
# The new contribution divides the greedy multiplier at each index
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem face_input_charge (hp : IsPrime p) (hz : 0<z) (hi : CornerIndex z i) :
    faceInput p z i∣multiplier (p*i) := by
  have hp' := Nat.zero_lt_of_lt hp.large
  have hu := positive (Nat.mul_pos hp' hi.1)
  rw [faceInput,cofaceFree,←residual_cancel hu,Nat.mul_comm (a z)]
  apply tie_fund_charge hp hi.1 (Nat.dvd_mul_left_of_dvd (divides hi.2.2) _)
  intro j hj hl hd
  apply (residual_spec (positive (Nat.mul_pos hp' hj))).mp
  exact Finset.dvd_lcm (f:=cofaceFree p z) ((face_mem hz).mpr
    ⟨⟨hj,Nat.lt_trans hl hi.2.1,Nat.dvd_trans hd hi.2.2⟩,hl⟩)

theorem face_input_pos (hp : 0<p) (hi : 0< i) :
    0<faceInput p z i :=
  Nat.pos_of_dvd_of_pos (residual_dvd ..) (coface_free_pos hp hi)

theorem face_before_spec (hp : 0<p) (hz : 0<z) :
    faceBefore p z n∣b ↔ ∀ j, CornerIndex z j → j<n → a (p*j)∣b*a z := by
  constructor
  · intro hd j hj hl
    exact (residual_spec (positive (Nat.mul_pos hp hj.1))).mp
      (Nat.dvd_trans (Finset.dvd_lcm (f:=cofaceFree p z)
        ((face_mem hz).mpr ⟨hj,hl⟩)) hd)
  intro he
  unfold faceBefore faceOld
  apply Finset.lcm_dvd
  intro j hj
  obtain ⟨hi,hl⟩ := (face_mem hz).mp hj
  exact (residual_spec (positive (Nat.mul_pos hp hi.1))).mpr (he _ hi hl)

theorem face_after_spec (hp : 0<p) (hq : 0<q) (hz : 0<z) :
    faceAfter p q z n∣b ↔ ∀ j, CornerIndex z j → j<n → a (q*p*j)∣b*a (q*z) := by
  constructor
  · intro hd j hj hl
    exact (coface_ask_spec hq hp hz hj.1 hj.2.2).mp
      (Nat.dvd_trans (Finset.dvd_lcm (f:=cofaceAsk q p z)
        ((face_mem hz).mpr ⟨hj,hl⟩)) hd)
  intro he
  unfold faceAfter faceNext
  apply Finset.lcm_dvd
  intro j hj
  obtain ⟨hi,hl⟩ := (face_mem hz).mp hj
  exact (coface_ask_spec hq hp hz hi.1 hi.2.2).mpr (he _ hi hl)

end A211384Rounding
#print axioms A211384Rounding.face_input_charge
#print axioms A211384Rounding.face_input_pos
#print axioms A211384Rounding.face_before_spec
#print axioms A211384Rounding.face_after_spec
