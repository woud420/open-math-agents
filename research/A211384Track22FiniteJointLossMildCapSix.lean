import A211384Track22FiniteJointLossMildCapSeventy

/-!
# Six remaining primes on the opposite side of a support starting with five
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

def JointCapSix (q : Nat) :=
  q=13 ∨ q=19 ∨ q=23 ∨ q=41 ∨ q=43 ∨ q=47

theorem Peak.joint_cap_six (h : Peak 2 q z) (hz : 27≤z)
    (hs : (test 2 q z).oneSided (a (z-1)+2)) (hf : (test 2 q z).fits (a (z-1)+2))
    (hh : a (z-1)<2*(slots 2 q z+1))
    (hd : Q 2 z*a (z-1)<6*Q 2 (z-1))
    (ho : ¬2∣z) (hc : z.primeFactors.card≤6) (h₅ : 5∣z) :
    JointCapSix q := by
  have h₁ := h.joint_cap_eight hz hs hf hh hd ho hc h₅
  by_contra! he
  unfold JointCapSix at he
  unfold JointCapEight at h₁
  obtain rfl|rfl : q=67 ∨ q=73 := by omega
  · exact h.joint_cap_sixty hz hs hf hh hd ho hc h₅
  exact h.joint_cap_seventy hz hs hf hh hd ho hc h₅

theorem Peak.joint_cap_descent (h : Peak 2 q z) (hz : 27≤z)
    (hs : (test 2 q z).oneSided (a (z-1)+2))
    (hh : a (z-1)<2*(slots 2 q z+1))
    (hd : 6*Q q (z-1)≤Q q z*a (z-1)) (ho : ¬2∣z) (hc : z.primeFactors.card≤6)
    (h₅ : 5∣z) (he : ¬JointCapSix q) (hn : ¬Nat.Prime z) :
    FailedComposite 2 q z ∧ Earlier (2*q*z) :=
  h.test_descent (by omega) hn fun hf=>he (h.joint_cap_six hz hs hf hh
    ((h.drop_high hz hs hf hh).resolve_right (Nat.not_lt_of_ge hd)) ho hc h₅)

end A211384Rounding
#print axioms A211384Rounding.Peak.joint_cap_six
#print axioms A211384Rounding.Peak.joint_cap_descent
