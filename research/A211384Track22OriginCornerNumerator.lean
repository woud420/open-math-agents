import A211384Track22OriginCornerJoint
import A211384Track22OriginRungCover
import A211384Track22DebtStep

/-!
# The opposite fraction at all earlier top deletions
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

def cornerNum (p q z : Nat) :=
  residual (a z*modulus (p*q*z)) (a (p*z)*a (q*z))

def cutNum (p q z w : Nat) :=
  residual (a z*a (p*q*w)) (a (p*z)*a (q*z))

theorem corner_num_pos (hz : 0<z) : 0<cornerNum p q z :=
  Nat.pos_of_dvd_of_pos (residual_dvd ..) (Nat.mul_pos (positive hz) (modulus_pos _))

theorem corner_num_ratio (hp : 1<p) (hq : 0<q) (hz : 0<z) :
    cornerNum p q z=residual (K p (q*z)) (Q p z) := by
  rw [←residual_scale (pitch_pos hp (Nat.mul_pos hq hz))
    (Nat.mul_pos (positive hz) (positive (Nat.mul_pos hq hz))),
    Nat.mul_left_comm (K p (q*z)),pitch hp (Nat.mul_pos hq hz),
    ←Nat.mul_assoc (Q p z),quot,cornerNum,Nat.mul_assoc p q]

theorem cut_num_dvd (hp : 0<p) (hq : 0<q) (hz : 0<z)
    (hw : 0<w ∧ w<z ∧ w∣z) : cutNum p q z w∣cornerNum p q z := by
  have hv := Nat.mul_pos hp hq
  exact corner_restrict (Nat.mul_pos (positive hz) (positive (Nat.mul_pos hv hw.1)))
    (Nat.mul_pos (positive hz) (modulus_pos _))
    (Nat.mul_dvd_mul_left _ ((part_spec _ _ _).mp (Nat.dvd_refl _) _ (Nat.mul_pos hv hw.1)
      (Nat.mul_lt_mul_of_pos_left hw.2.1 hv) (Nat.mul_dvd_mul_left _ hw.2.2))) (Nat.dvd_refl _)

theorem corner_num_finish (hp : IsPrime p) (hq : IsPrime q) (hz : 1<z)
    (he : a z=modulus z) (ha : a (p*z)=modulus (p*z)) (hb : a (q*z)=modulus (q*z))
    (hh : ∀ r w, IsPrime r → z=r*w → cutNum p q z w∣b) :
    cornerNum p q z∣b := by
  have hz' := Nat.zero_lt_of_lt hz
  have hp' := Nat.zero_lt_of_lt hp.large
  have hq' := Nat.zero_lt_of_lt hq.large
  apply (residual_spec (Nat.mul_pos (positive hz') (modulus_pos _))).mpr
  have hd : a z∣b*(a (p*z)*a (q*z)) := Nat.dvd_mul_left_of_dvd
    (Nat.dvd_mul_right_of_dvd (divides (Nat.dvd_mul_left ..)) _) _
  obtain ⟨k,hk⟩ := hd
  rw [hk]
  apply Nat.mul_dvd_mul_left
  suffices hv : RungCover z (p*q) k from hv.pair hp hq he ha hb
  intro r w hr hw
  have hw' := Nat.pos_of_mul_pos_left (show 0<r*w by omega)
  have hv := (residual_spec (Nat.mul_pos (positive hz')
    (positive (Nat.mul_pos (Nat.mul_pos hp' hq') hw')))).mp (hh r w hr hw)
  rw [hk] at hv
  exact Nat.dvd_of_mul_dvd_mul_left (positive hz') hv

end A211384Rounding
#print axioms A211384Rounding.corner_num_ratio
#print axioms A211384Rounding.cut_num_dvd
#print axioms A211384Rounding.corner_num_finish
