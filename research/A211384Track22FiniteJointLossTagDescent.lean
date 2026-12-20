import A211384Track22FiniteJointLossTagRate

/-!
# Descent if there are too few private powers on the logarithmic scale
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem Prior.joint_tag_admissible (h : Prior n) (hn : z≤n) (hz : 15000≤z)
    (hh : 12≤jointTagBits z) :
    2^(280*jointTagGoal z*jointTagLog z)≤a (jointTwinRest (z/15)) := by
  have hl : jointTagLog z=Nat.log 2 (jointTwinRest (z/15)) := Nat.log2_eq_log_two
  have hu : jointTagBits z=Nat.log 2 (jointTagLog z)+1 := by
    rw [jointTagBits,Nat.log2_eq_log_two]
  have ho := h.dilation_log (lt_of_lt_of_le (joint_twin_rest_cube hz).2 hn) hl hu hh
  apply (Nat.pow_le_pow_iff_left (show 352*jointTagBits z≠0 by omega)).mp
  rw [←Nat.pow_mul]
  apply le_trans _ ho
  apply Nat.pow_le_pow_right (by decide)
  have hm := Nat.div_mul_le_self (jointTagLog z) (100000*jointTagBits z)
  rw [show 280*jointTagGoal z*jointTagLog z*(352*jointTagBits z)=
    jointTagGoal z*(98560*jointTagBits z)*jointTagLog z by ring,Nat.pow_two]
  apply Nat.mul_le_mul_right
  exact le_trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (by decide : 98560≤100000))) hm

theorem Peak.joint_three_rate (h : Peak 2 q z) (hz : 15000≤z)
    (hs : (test 2 q z).oneSided (a (z-1)+2)) (hf : (test 2 q z).fits (a (z-1)+2))
    (hh : a (z-1)<2*(slots 2 q z+1))
    (hc : ¬Nat.Prime z) (ho : ¬2∣z) (hu : 12≤jointTagBits z)
    (hb : 0<b) (hb' : b≤2^(10*jointTagGoal z)) (hd : 0<d) (hd' : d≤z^jointTagGoal z)
    (he : JointPlaceSparse z (jointTagGoal z)) :
    JointThree 2 q z b d := by
  have := h.pair.right.large
  have hn := Nat.le_mul_of_pos_left z (by omega : 0<2*q)
  apply h.joint_three (by omega) hs hf hh hc ho hb hd he
  exact le_trans (joint_tag_price hz hu hb' hd') (le_trans
    (h.before.joint_tag_admissible hn hz hu) (Nat.le_mul_of_pos_left _ (by decide)))

theorem Peak.joint_three_rate_descent (h : Peak 2 q z) (hz : 15000≤z)
    (hc : ¬Nat.Prime z) (hs : (test 2 q z).oneSided (a (z-1)+2))
    (hh : a (z-1)<2*(slots 2 q z+1)) (ho : ¬2∣z) (hu : 12≤jointTagBits z)
    (hd : 0<d) (hd' : d≤z^jointTagGoal z)
    (he : JointPlaceSparse z (jointTagGoal z))
    (ht : ¬JointThree 2 q z (Nat.lcmUpto (jointTagGoal z)) d) :
    FailedComposite 2 q z ∧ Earlier (2*q*z) :=
  h.test_descent (by omega) hc fun hf=>ht (h.joint_three_rate hz hs hf hh hc ho hu
    (Nat.lcmUpto_pos _) (tie_lcm_limit _) hd hd' he)

end A211384Rounding
#print axioms A211384Rounding.Prior.joint_tag_admissible
#print axioms A211384Rounding.Peak.joint_three_rate
#print axioms A211384Rounding.Peak.joint_three_rate_descent
