import A211384Track22FiniteJointLossMildBridgeSeventy

/-!
# Eleven remaining opposite primes for binary drop with the smallest divisor five
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem joint_bridge_orbit (he : z.primeFactors={5,7,11,13,17,19}) :
    JointOrbitPoint z 5 ∧ JointOrbitPoint z 7 ∧ JointOrbitPoint z 11 ∧ JointOrbitPoint z 13 ∧
    JointOrbitPoint z 19 :=
  ⟨⟨(joint_orbit_factor (show 5∈z.primeFactors by rw [he];decide)).dvd,by decide,by decide⟩,
   ⟨(joint_orbit_factor (show 7∈z.primeFactors by rw [he];decide)).dvd,by decide,by decide⟩,
   ⟨(joint_orbit_factor (show 11∈z.primeFactors by rw [he];decide)).dvd,by decide,by decide⟩,
   ⟨(joint_orbit_factor (show 13∈z.primeFactors by rw [he];decide)).dvd,by decide,by decide⟩,
   ⟨(joint_orbit_factor (show 19∈z.primeFactors by rw [he];decide)).dvd,by decide,by decide⟩⟩

def JointBridgeEleven (q : Nat) :=
  q=13 ∨ q=17 ∨ q=19 ∨ q=23 ∨ q=29 ∨ q=31 ∨ q=41 ∨ q=43 ∨ q=47 ∨ q=67 ∨ q=73

theorem Peak.joint_bridge_eleven (h : Peak 2 q z) (hz : 27≤z)
    (hs : (test 2 q z).oneSided (a (z-1)+2)) (hf : (test 2 q z).fits (a (z-1)+2))
    (hh : a (z-1)<2*(slots 2 q z+1))
    (hd : Q 2 z*a (z-1)<6*Q 2 (z-1))
    (ho : ¬2∣z) (hc : z.primeFactors.card≤6) (h₅ : 5∣z) :
    JointBridgeEleven q := by
  obtain ⟨ht,hu,hv,ha,hb⟩ := joint_bridge_orbit (h.joint_fold_support hz hs hf hh ho hc h₅)
  have h₀ := (h.high_slot (by omega) hs hf hh).1
  have h₁ := h.joint_bridge_five hz hs hf hh hd ho hc h₅
  by_contra! he
  unfold JointBridgeEleven at he
  unfold JointBridgeFive at h₁
  obtain rfl|rfl|rfl : q=53 ∨ q=71 ∨ q=97 := by omega
  · exact h.joint_bridge_double hz hs hf hh hd ho hc hb hv hu
      (by decide) (by decide) (m:=3) (by decide) (by decide) (by decide) (by omega)
  · exact h.joint_bridge_seventy hz hs hf hh hd ho hc ha hu ht
  exact h.joint_bridge_double hz hs hf hh hd ho hc ha hu ht
    (by decide) (by decide) (m:=9) (by decide) (by decide) (by decide) (by omega)

theorem Peak.joint_bridge_descent (h : Peak 2 q z) (hz : 27≤z)
    (hs : (test 2 q z).oneSided (a (z-1)+2))
    (hh : a (z-1)<2*(slots 2 q z+1))
    (hd : 6*Q q (z-1)≤Q q z*a (z-1)) (ho : ¬2∣z) (hc : z.primeFactors.card≤6)
    (h₅ : 5∣z) (he : ¬JointBridgeEleven q) (hn : ¬Nat.Prime z) :
    FailedComposite 2 q z ∧ Earlier (2*q*z) :=
  h.test_descent (by omega) hn fun hf=>he (h.joint_bridge_eleven hz hs hf hh
    ((h.drop_high hz hs hf hh).resolve_right (Nat.not_lt_of_ge hd)) ho hc h₅)

end A211384Rounding
#print axioms A211384Rounding.Peak.joint_bridge_eleven
#print axioms A211384Rounding.Peak.joint_bridge_descent
