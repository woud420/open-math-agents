import A211384Track22FiniteGreedyOriginGrant

/-!
# The same surviving factor is paid on both sides
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem origin_joint_left (hp : 1<p) (hq : 0<q) (hz : 0<z)
    (hi : CornerIndex z i) (hj : CornerIndex z j) (hd : originTail p z k∣d) :
    originJoint p q z d i j∣originPiece p (originCover p q z k) i := by
  have h₀ := positive (Nat.mul_pos (by omega : 0<p) hi.1)
  have h₁ := positive (Nat.mul_pos hq hj.1)
  have h₂ := Nat.mul_pos hq hz
  apply Nat.dvd_gcd
  · apply Nat.dvd_trans (Nat.gcd_dvd_left ..)
    rw [cornerRaw,←residual_cancel (Nat.mul_pos h₀ h₁),
      ←residual_scale h₀ (positive h₂)]
    apply corner_restrict (Nat.mul_pos h₀ h₁) (Nat.mul_pos h₀ (positive h₂))
      (Nat.mul_dvd_mul_left _ (divides (Nat.mul_dvd_mul_left _ hj.2.2)))
    rw [originCover,Nat.mul_assoc (originTail ..),Nat.mul_right_comm (K ..),pitch hp h₂,
      ←Nat.mul_assoc p q,Nat.mul_comm (modulus ..),Nat.mul_comm (originTail ..)]
    exact Nat.mul_dvd_mul_left _ hd
  exact Nat.dvd_trans (Nat.gcd_dvd_right ..) (Nat.dvd_trans
    (corner_charge (by omega) hq hi.1 hj.1) (Nat.gcd_dvd_left ..))

theorem origin_joint_swap (p q z d i j : Nat) :
    originJoint p q z d i j=originJoint q p z d j i := by
  unfold originJoint cornerRaw cornerNew cornerOld
  rw [Nat.mul_comm p q,Nat.mul_comm (a (p*i)) (a (q*j)),
    Nat.mul_comm (modulus (p*i)),Nat.mul_comm (a (p*i)) (modulus (q*j)),
    Nat.lcm_comm (a (q*j)*modulus (p*i))]

end A211384Rounding
#print axioms A211384Rounding.origin_joint_left
#print axioms A211384Rounding.origin_joint_swap
