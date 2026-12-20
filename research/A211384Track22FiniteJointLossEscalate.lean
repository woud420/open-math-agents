import A211384Track22FiniteJointLossAll
import A211384Track22FiniteGreedyOriginTransfer

/-!
# Allowing a fourth power of the least common multiple in the prescribed payment
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

def jointHigh (z : Nat) := (jointLog z)^2/(500000*jointBits z)

def jointPay (z c : Nat) := (Nat.lcmUpto (jointHigh z))^4*c

theorem joint_pay_pos (hc : 0<c) :
    0<jointPay z c := Nat.mul_pos (Nat.pow_pos (Nat.lcmUpto_pos _)) hc

theorem joint_high_lower (hz : 1<z) (hh : 72≤jointBits z) :
    jointLog z≤jointHigh z := by
  apply (Nat.le_div_iff_mul_le (by omega : 0<500000*jointBits z)).mpr
  rw [Nat.pow_two]
  apply Nat.mul_le_mul_left
  have he : jointBits z≤2^(jointBits z/2) := by
    apply le_trans _ (joint_bits_square (by omega : 40≤jointBits z))
    exact le_trans (Nat.le_succ _) (Nat.le_self_pow (by decide) _)
  apply le_trans _ (joint_bits_lower hz (by omega)).2.1
  apply le_trans (Nat.mul_le_mul (by decide : 500000≤2^19) he)
  rw [←Nat.pow_add]
  exact Nat.pow_le_pow_right (by decide) (by omega)

theorem Prior.joint_high_cost (h : Prior n) (hn : z≤n) (_hz : 1<z)
    (hh : 72≤jointBits z) :
    ((Nat.lcmUpto (jointHigh z))^4)^32≤a (z-1) := by
  have hl : jointLog z=Nat.log 2 (z-1) := Nat.log2_eq_log_two
  have hu : jointBits z=Nat.log 2 (jointLog z)+1 := by rw [jointBits,Nat.log2_eq_log_two]
  have ho := h.dilation_log (by omega : z-1<n) hl hu (by omega)
  by_contra! hv
  have hx := Nat.pow_lt_pow_left hv (by omega : 352*jointBits z≠0)
  apply Nat.not_lt_of_ge _ (lt_of_le_of_lt ho hx)
  apply le_trans (Nat.pow_le_pow_left (Nat.pow_le_pow_left
    (Nat.pow_le_pow_left (tie_lcm_limit _) _) _) _)
  rw [←Nat.pow_mul 2 (10*jointHigh z),←Nat.pow_mul 2 _ 32,←Nat.pow_mul]
  apply Nat.pow_le_pow_right (by decide)
  rw [show 10*jointHigh z*4*32*(352*jointBits z)=jointHigh z*(450560*jointBits z) by ring]
  exact le_trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (by decide : 450560≤500000)))
    (Nat.div_mul_le_self ..)

theorem Prior.joint_pay_cost (h : Prior n) (hn : z≤n) (hz : 1<z)
    (hh : 72≤jointBits z) (hc : (c*z^u*z^u)^32≤a (z-1)) :
    (jointPay z c*z^u*z^u)^16≤a (z-1) := by
  by_contra! he
  have hm := Nat.pow_lt_pow_left he (by decide : 2≠0)
  rw [jointPay,←Nat.pow_mul,Nat.mul_assoc _ c,Nat.mul_assoc,Nat.mul_pow,Nat.pow_two (a _)] at hm
  exact Nat.not_lt_of_ge (Nat.mul_le_mul (h.joint_high_cost hn hz hh) hc) hm

end A211384Rounding
#print axioms A211384Rounding.joint_high_lower
#print axioms A211384Rounding.Prior.joint_high_cost
#print axioms A211384Rounding.Prior.joint_pay_cost
