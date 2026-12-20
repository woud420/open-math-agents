import A211384Track22FiniteJointLossStripLine

/-!
# Descent unless seven distinct private multipliers have large ancestral powers
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem Peak.joint_lines (h : Peak 2 q z) (hz : 27≤z)
    (hs : (test 2 q z).oneSided (a (z-1)+2)) (hf : (test 2 q z).fits (a (z-1)+2))
    (hh : a (z-1)<2*(slots 2 q z+1))
    (hc : ¬Nat.Prime z) (ho : ¬2∣z)
    (hb : b∣Q 2 z) (ht : b.primeFactors.card≤2) (hy : a (z-1)<6*b)
    (hw : 2^(10*w*jointLength z)≤a (jointRest (z/15))) :
    JointLines (z/15) w := by
  obtain ⟨x,hx,hb'⟩ := h.joint_peel_binary hz hs hf hc hb ht hy
  have h₀ := (h.high_slot (by omega) hs hf hh).1
  have h₂ := h.modulus_square_high hz hs hf hh
  have hm := (h.step_resets (by omega) (by omega) hs hf).1
  rw [←hm] at h₂
  have := h.pair.right.large
  have hn := Nat.le_mul_of_pos_left z (by omega : 0<2*q)
  rw [show z/15=x by omega] at hw ⊢
  subst z

  have hr := lt_of_lt_of_le hy (Nat.mul_le_mul_left _ hb')
  have hw' : jointExclusion (15*x) w≤a (jointRest x) := by
    rw [Nat.pow_mul] at hw
    exact le_trans (Nat.pow_le_pow_left (tie_lcm_limit w) _) hw
  obtain ⟨l,g,hl⟩ := h.before.joint_family hn (by omega) ho hm h₂ hr
    (Nat.pow_pos (Nat.lcmUpto_pos _)) hw'
  exact hl.lines (by omega)

theorem Peak.joint_lines_descent (h : Peak 2 q z) (hz : 27≤z)
    (hc : ¬Nat.Prime z) (hs : (test 2 q z).oneSided (a (z-1)+2))
    (hh : a (z-1)<2*(slots 2 q z+1)) (ho : ¬2∣z)
    (hb : b∣Q 2 z) (ht : b.primeFactors.card≤2) (hy : a (z-1)<6*b)
    (hw : 2^(10*w*jointLength z)≤a (jointRest (z/15))) (he : ¬JointLines (z/15) w) :
    FailedComposite 2 q z ∧ Earlier (2*q*z) :=
  h.test_descent (by omega) hc (fun hf=>he (h.joint_lines hz hs hf hh hc ho hb ht hy hw))

theorem Peak.joint_panel_descent (h : Peak 2 q z) (hz : 27≤z)
    (hc : ¬Nat.Prime z) (hs : (test 2 q z).oneSided (a (z-1)+2))
    (hh : a (z-1)<2*(slots 2 q z+1)) (ho : ¬2∣z)
    (hb : b∣Q 2 z) (ht : b.primeFactors.card≤2) (hy : a (z-1)<6*b)
    (he : ¬JointPanel (z/15)) :
    FailedComposite 2 q z ∧ Earlier (2*q*z) :=
  h.test_descent (by omega) hc (fun hf=>he (h.joint_panel hz hs hf hh hc ho hb ht hy))

end A211384Rounding
#print axioms A211384Rounding.Peak.joint_lines
#print axioms A211384Rounding.Peak.joint_lines_descent
#print axioms A211384Rounding.Peak.joint_panel_descent
