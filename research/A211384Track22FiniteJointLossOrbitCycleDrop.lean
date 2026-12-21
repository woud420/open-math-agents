import A211384Track22FiniteJointLossOrbitCycle

/-!
# The cycle forces a smaller counterexample
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem Peak.joint_orbit_forbid (h : Peak 2 q z) (hz : 27≤z)
    (hs : (test 2 q z).oneSided (a (z-1)+2)) (hf : (test 2 q z).fits (a (z-1)+2))
    (hh : a (z-1)<2*(slots 2 q z+1))
    (ho : ¬2∣z) (hl : z.primeFactors.card≤6) :
    ¬JointOrbitCycle q z := by
  intro he
  let d := (2*z+2)/3
  have hd : 1<d ∧ d≤z-1 ∧ 2*z≤3*d := by unfold d;omega
  have h₁ := h.joint_orbit_cycle he hd.1 (by omega)
  have h₂ := (h.binary_above_square hz hs hf hh).2
  rw [←(h.step_resets (by omega) (by omega) hs hf).1] at h₂
  have hp := q_pos (by decide : 0<2) (by omega : 0<z)
  have hy := positive (by omega : 0<z-1)
  have hx : Q 2 z*a (z-1)<Q 3 d := by
    apply Nat.lt_of_mul_lt_mul_right (a:=a (z-1))
    rw [Nat.mul_assoc,←Nat.pow_two]
    apply lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left
      (lt_of_le_of_lt (Nat.pow_le_pow_left (Nat.le_succ _) 2) h₂) hp)
    rw [quot]
    exact le_trans (term_mono hd.2.2) (le_trans (quot ..).ge
      (Nat.mul_le_mul_left _ (term_mono hd.2.1)))
  have h₃ := Nat.pow_lt_pow_left hx (by decide : (3:Nat)≠0)
  rw [Nat.mul_pow] at h₃
  rw [show Q 2 z^5=Q 2 z^3*Q 2 z^2 by ring] at h₁
  have h₄ := Nat.lt_of_mul_lt_mul_left (lt_of_lt_of_le h₃ h₁)
  have h₅ := h.joint_orbit_power hz hs hf hh ho hl
  have h₆ := positive (Nat.sqrt_pos.mpr (by omega : 1≤z))
  exact Nat.not_lt_of_ge (Nat.le_mul_of_pos_left _ (Nat.pow_pos h₆))
    (lt_trans h₅ h₄)

theorem Peak.joint_orbit_cycle_descent (h : Peak 2 q z) (hz : 27≤z)
    (hc : ¬Nat.Prime z) (hs : (test 2 q z).oneSided (a (z-1)+2))
    (hh : a (z-1)<2*(slots 2 q z+1)) (ho : ¬2∣z)
    (hl : z.primeFactors.card≤6) (he : JointOrbitCycle q z) :
    FailedComposite 2 q z ∧ Earlier (2*q*z) :=
  h.test_descent (by omega) hc fun hf=>h.joint_orbit_forbid hz hs hf hh ho hl he

end A211384Rounding
#print axioms A211384Rounding.Peak.joint_orbit_forbid
#print axioms A211384Rounding.Peak.joint_orbit_cycle_descent
