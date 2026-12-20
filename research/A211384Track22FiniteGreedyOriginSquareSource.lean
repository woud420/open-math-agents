import A211384Track22FiniteGreedyOriginSquareMod

/-!
# A diagonal contribution is charged simultaneously to an earlier multiplier and its own strict ratio
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

def originAxis (p z c : Nat) := a z*modulus (p*p*z)*c

def originSquared (p z c i : Nat) :=
  residual (a (p*i)^2) (originAxis p z c)

def originLinear (p z c i : Nat) :=
  Nat.gcd (originSquared p z c i) (multiplier (p*i))

theorem origin_linear_pos (hp : 0<p) (hi : 0< i) (z c : Nat) :
    0<originLinear p z c i :=
  Nat.pos_of_dvd_of_pos (Nat.gcd_dvd_right ..) (mul_pos_of_step (Nat.mul_pos hp hi))

theorem origin_squared_corner (hp : 0<p) (hi : 0< i) (z c : Nat) :
    originSquared p z c i = residual (cornerRaw p p z i i) c := by
  rw [originSquared,originAxis,Nat.pow_two,residual_cancel
    (Nat.mul_pos (positive (Nat.mul_pos hp hi)) (positive (Nat.mul_pos hp hi)))]
  rfl

theorem origin_squared_old (hp : 0<p) (hi : CornerIndex z i)
    (hd : c∣d) :
    originSquared p z d i∣residual (lossDiv p p i) c := by
  have hh := corner_earlier hp hp hi.1 hi.1 hi.1 hi.2.1 hi.2.2 (Nat.dvd_refl _) (Nat.dvd_refl _)
  have hm : 0<lossDiv p p i := loss_pos hp hi.1
  rw [origin_squared_corner hp hi.1]
  exact corner_restrict (Nat.pos_of_dvd_of_pos hh hm) hm hh hd

theorem origin_squared_top (hp : 1<p) (hz : 0<z) (hc : 0< i) (hi : i∣z)
    (hd : c∣d) :
    originSquared p z d i∣residual (a (p*i)) (a z*originCancel p p z c) := by
  have hp' := Nat.zero_lt_of_lt hp
  have h₀ := positive (Nat.mul_pos hp' hc)
  have h₁ := Nat.mul_pos hp' hz
  rw [originSquared,originAxis,Nat.pow_two,←residual_scale h₀ (positive h₁)]
  apply corner_restrict (Nat.mul_pos h₀ h₀) (Nat.mul_pos h₀ (positive h₁))
    (Nat.mul_dvd_mul_left _ (divides (Nat.mul_dvd_mul_left _ hi)))
  rw [originCancel,Nat.mul_assoc (a z),Nat.mul_right_comm (K ..),pitch hp h₁,
    ←Nat.mul_assoc p p,←Nat.mul_assoc (a z)]
  exact Nat.mul_dvd_mul_left _ hd

theorem origin_linear_level (hp : 1<p) (hi : CornerIndex z i) (hd : c∣d) :
    originLinear p z d i∣originLevelCost p z (originCancel p p z c) i :=
  Nat.dvd_gcd (Nat.dvd_trans (Nat.gcd_dvd_left ..)
    (origin_squared_top hp (Nat.zero_lt_of_lt hi.2.1) hi.1 hi.2.2 hd)) (Nat.gcd_dvd_right ..)

end A211384Rounding
#print axioms A211384Rounding.origin_squared_old
#print axioms A211384Rounding.origin_squared_top
#print axioms A211384Rounding.origin_linear_level
