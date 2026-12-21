import A211384Track22FiniteJointLossMildBumpFinal

/-!
# All binary drops with a repeated least divisor five require q equal to 13
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem Peak.joint_bump_thirteen (h : Peak 2 q z) (hz : 27≤z)
    (hs : (test 2 q z).oneSided (a (z-1)+2)) (hf : (test 2 q z).fits (a (z-1)+2))
    (hh : a (z-1)<2*(slots 2 q z+1))
    (hd : Q 2 z*a (z-1)<6*Q 2 (z-1))
    (ho : ¬2∣z) (hc : z.primeFactors.card≤6) (hp : 25∣z) :
    q=13 := by
  have h₅ := dvd_trans (by decide : 5∣25) hp
  have h₁ := h.joint_cap_six hz hs hf hh hd ho hc h₅
  rcases h₁ with he|rfl|rfl|rfl|he|he
  · exact he
  · exact False.elim (h.joint_bump_nineteen hz hs hf hh hd ho hc h₅ hp)
  · have hr : JointOrbitPoint z 25 := ⟨hp,by decide,by decide⟩
    have ht := (joint_bridge_orbit (h.joint_fold_support hz hs hf hh ho hc h₅)).2.2.2.1
    have h₀ := (h.high_slot (by omega) hs hf hh).1
    exact False.elim (h.joint_cap_pair hz hs hf hh ho hc h₅ hr ht
      (by decide) (by decide) (by decide) (by omega))
  · exact False.elim (h.joint_bump_forty hz hs hf hh hd ho hc h₅ hp)
  · exact False.elim (h.joint_bump_final hz hs hf hh hd ho hc h₅ hp (.inl he))
  exact False.elim (h.joint_bump_final hz hs hf hh hd ho hc h₅ hp (.inr he))

theorem Peak.joint_bump_descent (h : Peak 2 q z) (hz : 27≤z)
    (hs : (test 2 q z).oneSided (a (z-1)+2))
    (hh : a (z-1)<2*(slots 2 q z+1))
    (hd : 6*Q q (z-1)≤Q q z*a (z-1)) (ho : ¬2∣z) (hc : z.primeFactors.card≤6)
    (h₅ : 25∣z) (he : q≠13) (hn : ¬Nat.Prime z) :
    FailedComposite 2 q z ∧ Earlier (2*q*z) :=
  h.test_descent (by omega) hn fun hf=>he (h.joint_bump_thirteen hz hs hf hh
    ((h.drop_high hz hs hf hh).resolve_right (Nat.not_lt_of_ge hd)) ho hc h₅)

end A211384Rounding
#print axioms A211384Rounding.Peak.joint_bump_thirteen
#print axioms A211384Rounding.Peak.joint_bump_descent
