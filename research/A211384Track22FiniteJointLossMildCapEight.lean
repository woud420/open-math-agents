import A211384Track22FiniteJointLossMildCapPair

/-!
# Eight opposite primes remain in the binary drop case with smallest divisor five
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

def JointCapEight (q : Nat) :=
  q=13 ∨ q=19 ∨ q=23 ∨ q=41 ∨ q=43 ∨ q=47 ∨ q=67 ∨ q=73

theorem Peak.joint_cap_eight (h : Peak 2 q z) (hz : 27≤z)
    (hs : (test 2 q z).oneSided (a (z-1)+2)) (hf : (test 2 q z).fits (a (z-1)+2))
    (hh : a (z-1)<2*(slots 2 q z+1))
    (hd : Q 2 z*a (z-1)<6*Q 2 (z-1))
    (ho : ¬2∣z) (hc : z.primeFactors.card≤6) (h₅ : 5∣z) :
    JointCapEight q := by
  obtain ⟨_,hu,hv,_,hb⟩ := joint_bridge_orbit (h.joint_fold_support hz hs hf hh ho hc h₅)
  have h₀ := (h.high_slot (by omega) hs hf hh).1
  have h₁ := h.joint_bridge_eleven hz hs hf hh hd ho hc h₅
  by_contra! he
  unfold JointCapEight at he
  unfold JointBridgeEleven at h₁
  have h₃ : JointOrbitPoint z 35 :=
    ⟨(show Nat.Coprime 5 7 by decide).mul_dvd_of_dvd_of_dvd h₅ hu.1,by decide,by decide⟩
  rcases (show q=17 ∨ 29≤q ∧ q<35 by omega) with hq|hq
  · exact h.joint_cap_pair hz hs hf hh ho hc h₅ hb hv (by omega) (by decide) (by omega) (by omega)
  exact h.joint_cap_pair hz hs hf hh ho hc h₅ h₃ hb (by omega) (by decide) (by omega) (by omega)

end A211384Rounding
#print axioms A211384Rounding.Peak.joint_cap_eight
