import A211384Track22FiniteJointLossTwinResult

/-!
# Eight private prime powers with an explicit growth rate
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem Peak.joint_twin_rate (h : Peak 2 q z) (hz : 27≤z)
    (hs : (test 2 q z).oneSided (a (z-1)+2)) (hf : (test 2 q z).fits (a (z-1)+2))
    (hh : a (z-1)<2*(slots 2 q z+1))
    (hc : ¬Nat.Prime z) (ho : ¬2∣z)
    (hb : b∣Q 2 z) (ht : b.primeFactors.card≤2) (hy : a (z-1)<6*b)
    (hw : 12≤jointStripBits (z/15)) :
    JointTwinLines (z/15) (jointStripGoal (z/15)) := by
  obtain ⟨x,hx,_⟩ := h.joint_peel_binary hz hs hf hc hb ht hy
  have h₀ := (h.high_slot (by omega) hs hf hh).1

  apply h.joint_twin_lines hz hs hf hh hc ho hb ht hy
  have := h.pair.right.large
  have hn := Nat.le_mul_of_pos_left z (by omega : 0<2*q)
  rw [show z/15=x by omega] at hw ⊢
  subst z
  have ht' : 605≤x := by
    by_contra! hx'
    have hf := joint_rest_length (by omega) hw
    have hu := Nat.le_log2 (n:=jointStripLog x) (k:=11)
    have hu' : jointStripLog x≠0 := by
      intro he
      rw [jointStripBits,he,show Nat.log2 0=0 by decide] at hw
      omega
    have hh' := (hu hu').mp (by unfold jointStripBits at hw;omega)
    have hv := (Nat.le_log2 (n:=jointRest x) (by
      have := (joint_rest_growth (by omega : 100≤x)).1;omega : jointRest x≠0)).mp
      (show 11≤(jointRest x).log2 by unfold jointStripLog at hh';omega)
    have h₁ := min_le_right (Nat.sqrt (5*x)) (x/9)
    unfold jointRest at hv
    omega
  have hh' : Nat.sqrt (5*x)≤x/11 := by
    apply (Nat.le_div_iff_mul_le (by decide)).mpr
    have hi := Nat.sqrt_le (5*x)
    nlinarith
  rw [jointTwinRest,min_eq_left hh']
  have hh'' := h.before.joint_rest_admissible hn (by omega : 100≤x) hw
  rwa [jointRest,min_eq_left (le_trans hh' (by omega : x/11≤x/9))] at hh''

theorem Peak.joint_twin_rate_descent (h : Peak 2 q z) (hz : 27≤z)
    (hc : ¬Nat.Prime z) (hs : (test 2 q z).oneSided (a (z-1)+2))
    (hh : a (z-1)<2*(slots 2 q z+1)) (ho : ¬2∣z)
    (hb : b∣Q 2 z) (ht : b.primeFactors.card≤2) (hy : a (z-1)<6*b)
    (hw : 12≤jointStripBits (z/15)) (he : ¬JointTwinLines (z/15) (jointStripGoal (z/15))) :
    FailedComposite 2 q z ∧ Earlier (2*q*z) :=
  h.test_descent (by omega) hc (fun hf=>he (h.joint_twin_rate hz hs hf hh hc ho hb ht hy hw))

end A211384Rounding
#print axioms A211384Rounding.Peak.joint_twin_rate
#print axioms A211384Rounding.Peak.joint_twin_rate_descent
