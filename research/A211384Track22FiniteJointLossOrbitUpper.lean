import A211384Track22FiniteJointLossOrbitPut

/-!
# The five-thirds bound for seven-prime supports avoiding two through seven
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem Peak.joint_hept_final (h : Peak 2 q z) (hz : 27≤z)
    (hs : (test 2 q z).oneSided (a (z-1)+2)) (hf : (test 2 q z).fits (a (z-1)+2))
    (hh : a (z-1)<2*(slots 2 q z+1))
    (hl : z.primeFactors.card=7)
    (hp : (∏ r∈z.primeFactors,jointHept z r)≤a (z-1)^7) :
    a (Nat.sqrt z)*Q 2 z^3<a (z-1)^5 := by
  obtain ⟨hm,ha,_⟩ := h.step_resets (by omega) (by omega) hs hf
  have h₁ := le_trans (joint_hept_put h.base hl hm ha) hp
  have h₂ := (h.binary_above_square hz hs hf hh).2
  rw [←hm] at h₂
  have h₃ := lt_of_le_of_lt (Nat.pow_le_pow_left (Nat.le_succ _) 2) h₂
  have h₄ := Nat.mul_pos (positive (Nat.sqrt_pos.mpr (by omega : 1≤z)))
    (Nat.pow_pos (n:=3) (q_pos (by decide : 0<2) (by omega : 0<z)))
  apply Nat.lt_of_mul_lt_mul_right (a:=a (z-1)^2)
  exact lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left h₃ h₄) (le_trans h₁ (le_of_eq (by ring)))

theorem Peak.joint_hept_upper (h : Peak 2 q z) (hz : 27≤z)
    (hs : (test 2 q z).oneSided (a (z-1)+2)) (hf : (test 2 q z).fits (a (z-1)+2))
    (hh : a (z-1)<2*(slots 2 q z+1))
    (he : JointHept z) (hl : z.primeFactors.card=7) :
    a (Nat.sqrt z)*Q 2 z^3<a (z-1)^5 := by
  have hc : ¬Nat.Prime z := by
    intro hp
    rw [Nat.Prime.primeFactors hp,Finset.card_singleton] at hl
    omega
  have hq := h.pair.right.large
  exact h.joint_hept_final hz hs hf hh hl
    (h.before.joint_hept_seven hc (Nat.le_mul_of_pos_left _ (by omega)) he hl)

theorem Peak.joint_hept_descent (h : Peak 2 q z) (hz : 27≤z)
    (hc : ¬Nat.Prime z) (hs : (test 2 q z).oneSided (a (z-1)+2))
    (hh : a (z-1)<2*(slots 2 q z+1)) (he : JointHept z)
    (hl : z.primeFactors.card=7) (hu : a (z-1)^5≤a (Nat.sqrt z)*Q 2 z^3) :
    FailedComposite 2 q z ∧ Earlier (2*q*z) :=
  h.test_descent (by omega) hc fun hf=>Nat.not_lt_of_ge hu (h.joint_hept_upper hz hs hf hh he hl)

end A211384Rounding
#print axioms A211384Rounding.Peak.joint_hept_final
#print axioms A211384Rounding.Peak.joint_hept_upper
#print axioms A211384Rounding.Peak.joint_hept_descent
