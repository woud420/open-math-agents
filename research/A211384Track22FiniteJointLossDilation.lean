import A211384Track22FiniteJointLossCommon

/-!
# Superpolynomial growth of the bounded side and almost-polynomial growth of the common factor
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem Prior.joint_power_scale (h : Prior n) (hz : 1<z) (hn : z≤n)
    (hh : 72≤jointBits z)
    (hx : a (z-1)<x^u) (hv : 0<v)
    (hd : 704*y*u*jointBits z≤jointLog z*v) :
    z^y<x^v := by
  have hl : jointLog z=Nat.log 2 (z-1) := Nat.log2_eq_log_two
  have hu : jointBits z=Nat.log 2 (jointLog z)+1 := by rw [jointBits,Nat.log2_eq_log_two]
  have ho := h.dilation_log (by omega : z-1<n) hl hu (by omega)
  obtain ⟨ha,_,hb,_⟩ := joint_bits_lower hz (by omega)
  have hc := lt_of_le_of_lt ho (Nat.pow_lt_pow_left hx (by omega))
  by_contra! he
  have hg := Nat.pow_lt_pow_left hc hv.ne'
  rw [←Nat.pow_mul,←Nat.pow_mul x,←Nat.pow_mul,Nat.mul_comm (_*_) v,Nat.pow_mul x] at hg
  have ht := le_trans he (Nat.pow_le_pow_left (le_trans hb (Nat.pow_le_pow_right
    (by decide) (by omega : jointLog z+1≤2*jointLog z))) _)
  apply Nat.not_lt_of_ge _ hg
  apply le_trans (Nat.pow_le_pow_left ht _)
  rw [←Nat.pow_mul 2 (2*jointLog z),←Nat.pow_mul]
  apply Nat.pow_le_pow_right (by decide)
  rw [show 2*jointLog z*y*(u*(352*jointBits z))=
    704*y*u*jointBits z*jointLog z by ring]
  exact le_trans (Nat.mul_le_mul_right _ hd) (Nat.le_of_eq (by ring))

theorem JointPrecise.scale (he : JointPrecise p q z k b c u)
    (h : Peak p q z) (hh : 72≤jointBits z) (hk : 0<k) :
    z^jointBits z<jointStepLcm p z^(225302528*k) ∧
    z<jointBoth p q z^(225370112*k*jointBits z) := by
  have hn := Nat.le_mul_of_pos_left z (Nat.mul_pos
    (Nat.zero_lt_of_lt h.pair.left.large) (Nat.zero_lt_of_lt h.pair.right.large))
  have hx := joint_limit_le h.base hh hk
  have hp := Nat.zero_lt_of_lt h.pair.left.large
  constructor
  · apply h.before.joint_power_scale h.base hn hh (he.left hp) (by omega)
    apply le_trans _ (le_trans (Nat.mul_le_mul_left 22528 hx) _)
    · exact Nat.le_of_eq (by ring)
    exact Nat.le_of_eq (by ring)
  conv => lhs;rw [←Nat.pow_one z]
  have hl := (joint_bits_lower h.base (by omega)).1
  have hv := (joint_bits_lower h.base (by omega)).2.2.1
  have ha := (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp
    (le_trans (Nat.log2_self_le h.base.ne_zero) hv)
  apply h.before.joint_power_scale h.base hn hh (he.shared hp)
    (Nat.mul_pos (by omega) (by omega))
  have h₁ := le_trans (Nat.le_mul_of_pos_right (jointLimit z k+1) (Nat.pow_pos
    (by omega : 0<jointBits z))) hx
  have h₂ := Nat.le_mul_of_pos_left (jointLog z) hk
  have h₃ : jointLimit z k+1+z.log2≤10004*(k*jointLog z) := by
    rw [Nat.mul_assoc] at h₁
    omega
  apply le_trans _ (le_trans (Nat.mul_le_mul_right (jointBits z)
    (Nat.mul_le_mul_left 22528 h₃)) _)
  · exact Nat.le_of_eq (by ring)
  exact Nat.le_of_eq (by ring)

end A211384Rounding
#print axioms A211384Rounding.Prior.joint_power_scale
#print axioms A211384Rounding.JointPrecise.scale
