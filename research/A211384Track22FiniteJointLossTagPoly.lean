import A211384Track22FiniteJointLossTagThree

/-!
# Three simultaneous large powers after any polynomial charge
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem joint_tag_poly (hz : 2≤z) (hb : b≤2^u) (hd : d≤c*z^k) :
    jointTagBill z b d≤c*z^(k+3*u) := by
  have hl : 1≤z.log2 := (Nat.le_log2 (by omega)).mpr (by omega)
  rw [jointTagBill,jointTagBase,Nat.mul_assoc,←Nat.pow_add,
    Nat.pow_add z,←Nat.mul_assoc c]
  apply Nat.mul_le_mul hd
  have hh := Nat.log2_self_le (by omega : z≠0)
  apply le_trans (Nat.pow_le_pow_left hb _)
  rw [←Nat.pow_mul]
  apply le_trans _ (Nat.pow_le_pow_left hh _)
  rw [←Nat.pow_mul,Nat.mul_comm z.log2, Nat.mul_comm 3, Nat.mul_assoc]
  exact Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _ (by omega))

theorem joint_three_uniform (c k u w : Nat) :
    ∃ m, ∀ q z b d, Peak 2 q z → m≤z → ¬Nat.Prime z → ¬2∣z →
      (test 2 q z).oneSided (a (z-1)+2) → (test 2 q z).fits (a (z-1)+2) →
      a (z-1)<2*(slots 2 q z+1) → 0<b → b≤2^u → 0<d → d≤c*z^k →
      JointPlaceSparse z w → JointThree 2 q z b d := by
  obtain ⟨m,hm⟩ := joint_place_poly c (k+3*u) w
  refine ⟨m+27,?_⟩
  intro q z b d h hz hc ho hs hf hh hb hb' hd hd' he
  have := h.pair.right.large
  exact h.joint_three (by omega) hs hf hh hc ho hb hd he
    (hm _ z _ h.before (by omega) (Nat.le_mul_of_pos_left _ (by omega : 0<2*q))
      (joint_tag_poly (by omega) hb' hd'))

theorem joint_three_poly_descent (c k w : Nat) :
    ∃ m, ∀ q z d, Peak 2 q z → m≤z → ¬Nat.Prime z → ¬2∣z →
      (test 2 q z).oneSided (a (z-1)+2) → a (z-1)<2*(slots 2 q z+1) →
      0<d → d≤c*z^k → JointPlaceSparse z w →
      ¬JointThree 2 q z (Nat.lcmUpto w) d →
      FailedComposite 2 q z ∧ Earlier (2*q*z) := by
  obtain ⟨m,hm⟩ := joint_three_uniform c k (10*w) w
  refine ⟨m+27,?_⟩
  intro q z d h hz hc ho hs hh hd hd' he hu
  exact h.test_descent (by omega) hc (fun hf=>hu (hm q z _ d h (by omega) hc ho hs hf hh
    (Nat.lcmUpto_pos _) (tie_lcm_limit _) hd hd' he))

end A211384Rounding
#print axioms A211384Rounding.joint_tag_poly
#print axioms A211384Rounding.joint_three_uniform
#print axioms A211384Rounding.joint_three_poly_descent
