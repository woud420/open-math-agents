import A211384Track22FiniteJointLossMildGapDescent

/-!
# An explicit bound on the opposite prime when five divides z
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem joint_fold_rise (hq : 40756≤q) (hl : 3*s≤2*r) (he : JointOrbitRise 40756 r s) :
    JointOrbitRise q r s := by
  obtain ⟨w,rfl⟩ := Nat.exists_eq_add_of_le hq
  unfold JointOrbitRise at *
  have ht := Nat.mul_le_mul_left w hl
  linarith only [he,ht]

theorem joint_fold_cycle (he : z.primeFactors={5,7,11,13,17,19}) (hq : 40756≤q) :
    JointOrbitCycle q z := by
  have h {r s : Nat} (hr : r∈z.primeFactors) (hs : s∈z.primeFactors)
      (hc : Nat.Coprime r s) (hi : 1<r*s) (ho : ¬2∣r*s) : JointOrbitPoint z (r*s) :=
    ⟨hc.mul_dvd_of_dvd_of_dvd (joint_orbit_factor hr).dvd (joint_orbit_factor hs).dvd,hi,ho⟩
  have h₅ : 5∈z.primeFactors := by rw [he];decide
  have h₇ : 7∈z.primeFactors := by rw [he];decide
  have h₁₁ : 11∈z.primeFactors := by rw [he];decide
  have h₁₃ : 13∈z.primeFactors := by rw [he];decide
  have h₁₇ : 17∈z.primeFactors := by rw [he];decide
  have h₁₉ : 19∈z.primeFactors := by rw [he];decide
  exact ⟨187,119,77,143,95,h h₁₁ h₁₇ (by decide) (by decide) (by decide),
    h h₇ h₁₇ (by decide) (by decide) (by decide),
    h h₇ h₁₁ (by decide) (by decide) (by decide),
    h h₁₁ h₁₃ (by decide) (by decide) (by decide),
    h h₅ h₁₉ (by decide) (by decide) (by decide),
    joint_fold_rise hq (by decide) (by unfold JointOrbitRise;decide),joint_fold_rise hq (by decide) (by unfold JointOrbitRise;decide),
    .inr ⟨by decide,joint_fold_rise hq (by decide) (by unfold JointOrbitRise;decide),by decide⟩⟩

theorem Peak.joint_fold_limit (h : Peak 2 q z) (hz : 27≤z)
    (hs : (test 2 q z).oneSided (a (z-1)+2)) (hf : (test 2 q z).fits (a (z-1)+2))
    (hh : a (z-1)<2*(slots 2 q z+1))
    (ho : ¬2∣z) (hc : z.primeFactors.card≤6) (hd : 5∣z) :
    q<40756 := by
  by_contra! hq
  exact h.joint_orbit_forbid hz hs hf hh ho hc
    (joint_fold_cycle (h.joint_fold_support hz hs hf hh ho hc hd) hq)

end A211384Rounding
#print axioms A211384Rounding.Peak.joint_fold_limit
