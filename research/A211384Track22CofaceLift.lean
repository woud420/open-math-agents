import A211384Track22CofaceFactor
import A211384Track22OriginCornerFraction

/-!
# Exact cancellation at the following greedy term
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem coface_dilate (hp : 0<p) (hq : 0<q) (hi : 0< i) :
    cofaceFree p z i*cofaceLift p q z i=residual (a (p*q*i)) (a z) := by
  rw [cofaceFree,cofaceLift,cofaceBase,Nat.mul_comm p q,Nat.mul_assoc q p,
    ←quot q (p*i),coface_factor (positive (Nat.mul_pos hp hi)) (q_pos hq (Nat.mul_pos hp hi))]

theorem coface_paid (hp : 1<p) (hq : 0<q) (hz : 0<z) (hi : 0< i)
    (hl : i<z) (hd : i∣z) :
    cofaceFree p z i*cofaceLift p q z i∣K p (q*z)*Q q z := by
  have hp' := Nat.zero_lt_of_lt hp
  have hw := Nat.mul_pos hp' hq
  rw [coface_dilate hp' hq hi]
  apply (residual_spec (positive (Nat.mul_pos hw hi))).mpr
  rw [Nat.mul_assoc (K ..),quot,pitch hp (Nat.mul_pos hq hz),←Nat.mul_assoc p q]
  exact (part_spec _ _ _).mp (Nat.dvd_refl _) _ (Nat.mul_pos hw hi)
    (Nat.mul_lt_mul_of_pos_left hl hw) (Nat.mul_dvd_mul_left _ hd)

theorem coface_joint (hp : 1<p) (hq : 0<q) (hz : 0<z) (hi : 0< i)
    (hl : i<z) (hd : i∣z) :
    residual (cofaceFree p z i) (K p (q*z))*cofaceLift p q z i ∣
    Q q z*residual (K p (q*z)) (cofaceFree p z i) := by
  have hv : 0<cofaceFree p z i :=
    Nat.pos_of_dvd_of_pos (residual_dvd ..) (positive (Nat.mul_pos (by omega) hi))
  apply Nat.dvd_of_mul_dvd_mul_right (Nat.gcd_pos_of_pos_left (K p (q*z)) hv)
  rw [Nat.mul_right_comm (residual ..),residual_mul,Nat.mul_assoc (Q q z),
    Nat.gcd_comm,residual_mul,Nat.mul_comm (Q q z)]
  exact coface_paid hp hq hz hi hl hd

end A211384Rounding
#print axioms A211384Rounding.coface_dilate
#print axioms A211384Rounding.coface_paid
#print axioms A211384Rounding.coface_joint
