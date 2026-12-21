import A211384Track22FiniteJointLossMildBridgeShift

/-!
# The 7, 11 and 13 divisors restrict q to four short intervals
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem joint_bridge_seven (hz : 2869≤z) :
    (35≤q ∧ q<39 ∨ 55≤q ∧ q<65 ∨ 77≤q ∧ q<91 ∨ 99≤q ∧ q<117 ∨ 121≤q ∧ q<143) →
    JointBridge q z 13 11 ∧ JointBridge q z 11 7 := by
  rintro (hh|hh|hh|hh|hh)
  · exact ⟨⟨3,by decide,by omega,by omega,by omega⟩,⟨5,by decide,by omega,by omega,by omega⟩⟩
  · exact ⟨⟨5,by decide,by omega,by omega,by omega⟩,⟨7,by decide,by omega,by omega,by omega⟩⟩
  · exact ⟨⟨7,by decide,by omega,by omega,by omega⟩,⟨9,by decide,by omega,by omega,by omega⟩⟩
  · exact ⟨⟨9,by decide,by omega,by omega,by omega⟩,⟨11,by decide,by omega,by omega,by omega⟩⟩
  exact ⟨⟨11,by decide,by omega,by omega,by omega⟩,⟨13,by decide,by omega,by omega,by omega⟩⟩

theorem Peak.joint_bridge_seven (h : Peak 2 q z) (hz : 27≤z)
    (hs : (test 2 q z).oneSided (a (z-1)+2)) (hf : (test 2 q z).fits (a (z-1)+2))
    (hh : a (z-1)<2*(slots 2 q z+1))
    (hd : Q 2 z*a (z-1)<6*Q 2 (z-1))
    (ho : ¬2∣z) (hc : z.primeFactors.card≤6)
    (hr : JointOrbitPoint z 13) (hs' : JointOrbitPoint z 11) (ht : JointOrbitPoint z 7)
    (hl : q+26≤z) :
    q<35 ∨ (39≤q ∧ q<55) ∨ (65≤q ∧ q<77) ∨ (91≤q ∧ q<99) ∨ (117≤q ∧ q<121) := by
  have h₀ := (h.high_slot (by omega) hs hf hh).1
  have h₁ : q<143 := by
    by_contra! hh'
    exact h.joint_bridge_shift hz hs hf hh hd ho hc hr hs' ht hl (by decide) (by omega) (by omega)
  by_contra! he
  obtain ⟨ha,hb⟩ := A211384Rounding.joint_bridge_seven (q:=q) h₀ (by omega)
  exact h.joint_bridge_pair hz hs hf hh hd ho hc hr hs' ht ha hb (by decide)

end A211384Rounding
#print axioms A211384Rounding.Peak.joint_bridge_seven
