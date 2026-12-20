import A211384Track22FiniteJointLossMixed

/-!
# A sixteenfold margin for the same exponent threshold
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem joint_wide_bill {l h : Nat}
    (hb : 0<b) (hh : 0<h) (hw : (m+1)*h^2≤10001*k*l)
    (ht : 200000000*k*b≤l*h) :
    ((16*(Nat.lcmUpto b)^(m+1))^4)^(352*h)≤2^(l^2) := by
  apply le_trans (Nat.pow_le_pow_left (Nat.pow_le_pow_left (Nat.mul_le_mul_left _
    (Nat.pow_le_pow_left (tie_lcm_limit b) _)) _) _)
  rw [←Nat.pow_mul 2 (10*b),show 16=2^4 by decide,←Nat.pow_add,←Nat.pow_mul 2 _ 4,←Nat.pow_mul]
  apply Nat.pow_le_pow_right (by decide)
  have hy : (4+10*b*(m+1))*4≤56*b*(m+1) := by
    have hh' : 0<b*(m+1) := Nat.mul_pos hb (Nat.succ_pos _)
    rw [Nat.mul_assoc, Nat.mul_assoc 56]
    omega
  apply Nat.le_of_mul_le_mul_right _ hh
  apply le_trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hy))
  calc
    _ = 19712*b*((m+1)*h^2) := by ring
    _ ≤ 19712*b*(10001*k*l) := Nat.mul_le_mul_left _ hw
    _ = 197139712*k*b*l := by ring
    _ ≤ 200000000*k*b*l := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
      (Nat.mul_le_mul_right _ (by decide)))
    _ ≤ l*h*l := Nat.mul_le_mul_right _ ht
    _ = l^2*h := by ring

theorem Prior.joint_wide_savings (h : Prior n) (hz : 1<z) (hn : z≤n)
    (hh : 72≤jointBits z) (hk : 0<k) (hb : 0<b)
    (ht : 200000000*k*b≤jointLog z*jointBits z) :
    (16*(Nat.lcmUpto b)^(jointLimit z k+1))^4≤a (z-1) := by
  have he := joint_wide_bill hb (by omega : 0<jointBits z) (joint_limit_le hz hh hk) ht
  have hl : jointLog z=Nat.log 2 (z-1) := Nat.log2_eq_log_two
  have hu : jointBits z=Nat.log 2 (jointLog z)+1 := by rw [jointBits,Nat.log2_eq_log_two]
  have ho := h.dilation_log (by omega : z-1<n) hl hu (by omega)
  exact Nat.le_of_not_lt fun hw=>Nat.not_lt_of_ge (le_trans he ho)
    (Nat.pow_lt_pow_left hw (by omega))

theorem joint_wide_room {f g l e y r : Nat}
    (hr : 0<r) (hd' : 0<f*g*l*e) (hf : f^8≤y) (hg : g^4≤y)
    (hl : (16*l)^4≤y) (he : e^4≤y)
    (hh : y<16*r) : y<residual r (f*g*l*e)^8 := by
  by_contra! hu
  have hx : (residual r (f*g*l*e)*f)^4≤y := by
    by_contra! hw
    have hk := Nat.pow_lt_pow_left hw (by decide : 2≠0)
    rw [←Nat.pow_mul,Nat.mul_pow,Nat.pow_two y] at hk
    exact Nat.not_lt_of_ge (Nat.mul_le_mul hu hf) hk
  have ht := joint_surge_room hl hx hg he
  have hd := (residual_spec hr).mp (Nat.dvd_refl (residual r (f*g*l*e)))
  have hp : 0<residual r (f*g*l*e)*(f*g*l*e) :=
    Nat.mul_pos (Nat.pos_of_dvd_of_pos (residual_dvd ..) hr) hd'
  exact Nat.not_lt_of_ge (le_trans (Nat.mul_le_mul_left _ (Nat.le_of_dvd hp hd))
    (le_trans (Nat.le_of_eq (by ring)) ht)) hh

end A211384Rounding
#print axioms A211384Rounding.joint_wide_bill
#print axioms A211384Rounding.Prior.joint_wide_savings
#print axioms A211384Rounding.joint_wide_room
