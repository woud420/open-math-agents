import A211384Track22FiniteJointLossMildCapRise

/-!
# Two rows below z and above three halves force descent
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem Peak.joint_cap_rise (h : Peak 2 q z) (hz : 27≤z)
    (hs : (test 2 q z).oneSided (a (z-1)+2)) (hf : (test 2 q z).fits (a (z-1)+2))
    (hh : a (z-1)<2*(slots 2 q z+1))
    (ho : ¬2∣z) (hc : z.primeFactors.card≤6) (h₅ : 5∣z) :
    4096*(Q 2 z^2*a (z-1))<a (3*z+8) := by
  have hm := h.joint_cap_third hz hs hf hh ho hc h₅ (by omega : 3*((z+2)/3)≤z+2) (by omega)
  have h₁ := h.modulus_square_high hz hs hf hh
  have hq := h.pair.right.large
  rw [←(h.step_resets (by omega) (by omega) hs hf).1] at h₁
  rw [←quot] at hm
  exact A211384Rounding.joint_cap_rise h₁ hm
    (h.before.joint_cap_ceil hz (Nat.mul_le_mul_right _ (by omega))) (q_pos (by decide) (by omega))

theorem Peak.joint_cap_pair (h : Peak 2 q z) (hz : 27≤z)
    (hs : (test 2 q z).oneSided (a (z-1)+2)) (hf : (test 2 q z).fits (a (z-1)+2))
    (hh : a (z-1)<2*(slots 2 q z+1))
    (ho : ¬2∣z) (hc : z.primeFactors.card≤6) (h₅ : 5∣z)
    (hr : JointOrbitPoint z r) (hs' : JointOrbitPoint z s)
    (hl : q<r) (he : r≤2*s) (hu : 3*s<2*q) (ht : 8*s≤z) : False := by
  have h₁ : jointOrbitTerm q z r≤a (z-1) := by
    have h₀ := Nat.mul_lt_mul_of_pos_right hl
      (Nat.div_pos (Nat.le_of_dvd (by omega) hr.1) hr.pos)
    rw [←hr.ind] at h₀
    exact term_mono (by omega)
  have h₂ : 3*z+8≤2*(q*(z/s)) := by
    have h₀ := Nat.mul_le_mul_right (z/s) hu
    have h₃ := Nat.le_of_mul_le_mul_right (le_trans ht (le_of_eq
      (hs'.ind.trans (Nat.mul_comm ..)))) hs'.pos
    rw [Nat.succ_mul,Nat.mul_assoc,←hs'.ind,Nat.mul_assoc] at h₀
    omega
  have h₃ := le_trans (term_mono h₂) (h.joint_orbit_point hs').2
  have h₄ := le_trans (h.joint_orbit_bridge hs' hr he) (Nat.mul_le_mul_left _ h₁)
  have h₅' := le_trans h₃ (Nat.mul_le_mul_left _ h₄)
  rw [←Nat.mul_assoc,←Nat.pow_two] at h₅'
  exact Nat.not_lt_of_ge (le_trans h₅' (Nat.le_mul_of_pos_left _ (by decide : 0<4096)))
    (h.joint_cap_rise hz hs hf hh ho hc h₅)

end A211384Rounding
#print axioms A211384Rounding.Peak.joint_cap_rise
#print axioms A211384Rounding.Peak.joint_cap_pair
