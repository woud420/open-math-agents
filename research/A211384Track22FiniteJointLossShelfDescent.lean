import A211384Track22FiniteJointLossShelf

/-!
# A test involving distinct complete prime-power deletions and specified earlier losses
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

def jointShelfUsed (p q z : Nat) :=
  Nat.gcd (requirement p q z) (jointShelf p q z)

theorem Peak.joint_shelf_total (h : Peak p q z) (hz : 27≤z)
    (hs : (test p q z).oneSided (a (z-1)+2)) (hf : (test p q z).fits (a (z-1)+2)) :
    requirement p q z∣jointOutside p z*jointOutside q z*jointShelfUsed p q z := by
  have hp := Nat.zero_lt_of_lt h.pair.left.large
  have hq := Nat.zero_lt_of_lt h.pair.right.large
  have hz' := Nat.zero_lt_of_lt h.base
  have ht := requirement_pos hp hq hz'
  have hv : requirement p q z∣jointShelfAll p q z := by
    rw [←Nat.pow_one (jointShelfAll p q z)]
    apply joint_factor_compose ht (joint_shelf_all_pos hp hq hz')
    exact fun _ hr=>⟨_,h.joint_shelf_prime hz hs hf hr,by rw [Nat.one_mul]⟩
  unfold jointShelfUsed
  rw [←Nat.gcd_mul_left]
  exact Nat.dvd_gcd (Nat.dvd_mul_left ..) hv

theorem Peak.joint_shelf_bound (h : Peak p q z) (hz : 27≤z)
    (hs : (test p q z).oneSided (a (z-1)+2)) (hf : (test p q z).fits (a (z-1)+2))
    (hh : a (z-1)<b*requirement p q z) :
    a (z-1)<(b*jointShelfUsed p q z)^2 := by
  have hp := Nat.zero_lt_of_lt h.pair.left.large
  have hq := Nat.zero_lt_of_lt h.pair.right.large
  have hz' := Nat.zero_lt_of_lt h.base
  have hn := Nat.le_mul_of_pos_left z (Nat.mul_pos hp hq)
  have hm := h.joint_mixed hz hs hf
  have h₁ := h.before.joint_outside h.pair.left h.base hn hm
  have h₂ := h.before.joint_outside h.pair.right h.base hn hm
  have h₃ := Nat.mul_pos (Nat.mul_pos (joint_outside_pos (z:=z) hp) (joint_outside_pos (z:=z) hq))
    (Nat.gcd_pos_of_pos_left (jointShelf p q z) (requirement_pos hp hq hz'))
  have hu := lt_of_lt_of_le hh (Nat.mul_le_mul_left b
    (Nat.le_of_dvd h₃ (h.joint_shelf_total hz hs hf)))
  rw [Nat.mul_left_comm] at hu
  have ht : (jointOutside p z*jointOutside q z)^2≤a (z-1) := by
    by_contra! he
    have hv := Nat.pow_lt_pow_left he (by decide : 2≠0)
    rw [←Nat.pow_mul,Nat.mul_pow,Nat.pow_two (a _)] at hv
    exact Nat.not_lt_of_ge (Nat.mul_le_mul h₁ h₂) hv
  have hv := Nat.pow_lt_pow_left hu (by decide : 2≠0)
  rw [Nat.mul_pow,Nat.pow_two (a _)] at hv
  exact Nat.lt_of_mul_lt_mul_left (lt_of_lt_of_le hv (Nat.mul_le_mul_right _ ht))

theorem Peak.joint_shelf_descent (h : Peak p q z) (hz : 27≤z)
    (hs : (test p q z).oneSided (a (z-1)+2)) (hn : ¬Nat.Prime z)
    (hh : (a (z-1)<2*(slots p q z+1) ∧ (2*jointShelfUsed p q z)^2≤a (z-1)) ∨
      (a z≤8*(a (z-1)-1) ∧ Q p z≠2*Q p (q*z) ∧ (16*jointShelfUsed p q z)^2≤a (z-1))) :
    FailedComposite p q z ∧ Earlier (p*q*z) := by
  apply h.test_descent (by omega) hn
  intro hf
  rcases hh with ⟨ha,hb⟩|⟨ha,hb,hc⟩
  · have hv := corner_slot_limit h.pair.left.large h.pair.right.large (Nat.zero_lt_of_lt h.base)
    exact Nat.not_lt_of_ge hb (h.joint_shelf_bound hz hs hf (by omega))
  exact Nat.not_lt_of_ge hc (h.joint_shelf_bound hz hs hf
    (h.joint_overflow hz hs hf (Or.inr ⟨ha,hb⟩)))

end A211384Rounding
#print axioms A211384Rounding.Peak.joint_shelf_total
#print axioms A211384Rounding.Peak.joint_shelf_bound
#print axioms A211384Rounding.Peak.joint_shelf_descent
