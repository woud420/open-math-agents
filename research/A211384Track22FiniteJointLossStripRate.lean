import A211384Track22FiniteJointLossStripGrowth

/-!
# Rate of the obstruction to binary two-prime descent
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem Peak.joint_strip_rate (h : Peak 2 q z) (hz : 27≤z)
    (hs : (test 2 q z).oneSided (a (z-1)+2)) (hf : (test 2 q z).fits (a (z-1)+2))
    (hh : a (z-1)<2*(slots 2 q z+1))
    (hc : ¬Nat.Prime z) (ho : ¬2∣z)
    (hb : b∣Q 2 z) (ht : b.primeFactors.card≤2) (hy : a (z-1)<6*b)
    (hw : 12≤jointStripBits (z/15)) :
    JointLines (z/15) (jointStripGoal (z/15)) := by
  obtain ⟨x,hx,_⟩ := h.joint_peel_binary hz hs hf hc hb ht hy
  have h₀ := (h.high_slot (by omega) hs hf hh).1

  apply h.joint_lines hz hs hf hh hc ho hb ht hy
  have := h.pair.right.large
  have hn := Nat.le_mul_of_pos_left z (by omega : 0<2*q)
  rw [show z/15=x by omega] at hw ⊢
  subst z
  exact h.before.joint_rest_admissible hn (by omega) hw

theorem Peak.joint_strip_rate_descent (h : Peak 2 q z) (hz : 27≤z)
    (hc : ¬Nat.Prime z) (hs : (test 2 q z).oneSided (a (z-1)+2))
    (hh : a (z-1)<2*(slots 2 q z+1)) (ho : ¬2∣z)
    (hb : b∣Q 2 z) (ht : b.primeFactors.card≤2) (hy : a (z-1)<6*b)
    (hw : 12≤jointStripBits (z/15)) (he : ¬JointLines (z/15) (jointStripGoal (z/15))) :
    FailedComposite 2 q z ∧ Earlier (2*q*z) :=
  h.test_descent (by omega) hc (fun hf=>he (h.joint_strip_rate hz hs hf hh hc ho hb ht hy hw))

end A211384Rounding
#print axioms A211384Rounding.Peak.joint_strip_rate
#print axioms A211384Rounding.Peak.joint_strip_rate_descent
