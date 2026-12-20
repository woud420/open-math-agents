import A211384Track22FiniteJointLossTagFamily

/-!
# At least three private bilateral steps in every surviving sparse binary peak
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

def JointPlaceSparse (z w : Nat) :=
  ¬15∣z ∨ z.primeFactors.card≤9 ∨ ¬RungPanel (5*(z/15)) 5 213 7 ∨
    ¬JointTwinLines (z/15) w

def JointThree (p q z b d : Nat) := ∃ l⊆z.primeFactors.erase p, 3≤l.card ∧
  residual (requirement p q z) (jointTagBill z b d)∣l.lcm (spanRisePart p z) ∧
  JointTagLines p q z b d l

theorem Peak.joint_three (h : Peak 2 q z) (hz : 27≤z)
    (hs : (test 2 q z).oneSided (a (z-1)+2)) (hf : (test 2 q z).fits (a (z-1)+2))
    (hh : a (z-1)<2*(slots 2 q z+1)) (hc : ¬Nat.Prime z) (ho : ¬2∣z)
    (hb : 0<b) (hd : 0<d) (he : JointPlaceSparse z w)
    (hw : jointTagBill z b d^2*2^(10*w*jointLength z)≤9*a (jointTwinRest (z/15))) :
    JointThree 2 q z b d := by
  have hp := h.pair.left
  have hq := h.pair.right
  obtain ⟨_,ha,hv⟩ := h.step_resets (by omega) (by omega) hs hf
  obtain ⟨l,hl,hg,ht⟩ := joint_tag_family hp hq (by omega) ha hv hb hd
  refine ⟨l,hl,?_,hg,ht⟩
  by_contra! hh'
  let c := jointTagBill z b d
  have hd' : 0<c := Nat.mul_pos (Nat.mul_pos hd (Nat.pow_pos hb)) (Nat.pow_pos hb)
  have hy := lt_of_lt_of_le hh (Nat.mul_le_mul_left _
    (corner_slot_limit hp.large hq.large (by omega : 0<z)))
  have hy' : a (z-1)<(2*c)*residual (requirement 2 q z) c := by
    apply lt_of_lt_of_le hy
    rw [Nat.mul_assoc,Nat.mul_comm c]
    apply Nat.mul_le_mul_left
    apply le_trans _ (Nat.mul_le_mul_left _ (Nat.gcd_le_right (requirement 2 q z) hd'))
    rw [residual_mul]
  have hw' : (2*c)^2*2^(10*w*jointLength z)≤36*a (jointTwinRest (z/15)) := by
    rw [Nat.mul_pow,Nat.mul_assoc]
    exact le_trans (Nat.mul_le_mul_left _ hw) (by rw [←Nat.mul_assoc])
  obtain ⟨h₁,h₂,h₃,h₄⟩ := h.joint_place_size hz hs hf hh hc ho hl (by omega) hg hy' hw'
  rcases he with he|he|he|he
  · exact he h₁
  · omega
  · exact he h₃
  exact he h₄

theorem Peak.joint_three_descent (h : Peak 2 q z) (hz : 27≤z)
    (hc : ¬Nat.Prime z) (hs : (test 2 q z).oneSided (a (z-1)+2))
    (hh : a (z-1)<2*(slots 2 q z+1)) (ho : ¬2∣z)
    (hb : 0<b) (hd : 0<d) (he : JointPlaceSparse z w)
    (hw : jointTagBill z b d^2*2^(10*w*jointLength z)≤9*a (jointTwinRest (z/15)))
    (hu : ¬JointThree 2 q z b d) :
    FailedComposite 2 q z ∧ Earlier (2*q*z) :=
  h.test_descent (by omega) hc (fun hf=>hu (h.joint_three hz hs hf hh hc ho hb hd he hw))

end A211384Rounding
#print axioms A211384Rounding.Peak.joint_three
#print axioms A211384Rounding.Peak.joint_three_descent
