import A211384Track22FiniteJointLossCells

/-!
# The remaining denominator from small prime deletions exceeds half the square root
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem joint_core_dvd (hp : 0<p) (hq : 0<q) (hz : 0<z) :
    jointCore p q z∣requirement p q z := by
  apply Finset.lcm_dvd
  rintro ⟨r,s⟩ hrs
  obtain ⟨hr,hs⟩ := Finset.mem_product.mp hrs
  exact corner_raw_need hp hq hz (joint_index (Finset.mem_filter.mp hr).1)
    (joint_index (Finset.mem_filter.mp hs).1)

theorem joint_core_pos (hp : 0<p) (hq : 0<q) (hz : 0<z) :
    0<jointCore p q z :=
  Nat.pos_of_dvd_of_pos (joint_core_dvd hp hq hz) (requirement_pos hp hq hz)

theorem joint_cancel {Y A B C : Nat} (ha : A^4≤Y) (hb : B^4≤Y)
    (hh : Y<2*(A*B*C)) : Y<4*C^2 := by
  have ht : (A*B)^2≤Y := by
    by_contra! he
    have hu := Nat.pow_lt_pow_left he (by decide : 2≠0)
    rw [←Nat.pow_mul,Nat.mul_pow,Nat.pow_two Y] at hu
    exact Nat.not_lt_of_ge (Nat.mul_le_mul ha hb) hu
  have hu := Nat.pow_lt_pow_left hh (by decide : 2≠0)
  rw [Nat.mul_pow,Nat.mul_pow,Nat.pow_two Y] at hu
  apply Nat.lt_of_mul_lt_mul_right (a:=Y)
  exact lt_of_lt_of_le hu (by
    rw [Nat.mul_comm ((A*B)^2),←Nat.mul_assoc]
    exact Nat.mul_le_mul_left _ ht)

theorem Peak.joint_large (h : Peak p q z) (hz : 27≤z)
    (hs : (test p q z).oneSided (a (z-1)+2)) (hf : (test p q z).fits (a (z-1)+2))
    (hh : a (z-1)<2*(slots p q z+1)) :
    a (z-1)<4*jointCore p q z^2 := by
  have hp := h.pair.left
  have hq := h.pair.right
  have hp' := Nat.zero_lt_of_lt hp.large
  have hq' := Nat.zero_lt_of_lt hq.large
  have hv := (h.high_slot (by omega) hs hf hh).2.1
  have hn := Nat.le_mul_of_pos_left z (Nat.mul_pos hp' hq')
  obtain ⟨_,hl,hr⟩ := h.step_resets (by omega) (by omega) hs hf
  have hu := joint_core_limit hp hq (by omega) hl hr
  have hw := Nat.le_of_dvd (Nat.mul_pos (Nat.mul_pos (joint_far_pos hp') (joint_far_pos hq'))
    (joint_core_pos hp' hq' (by omega))) hu
  exact joint_cancel (h.before.joint_far hp hz hn hv) (h.before.joint_far hq hz hn hv)
    (lt_of_lt_of_le hh (Nat.mul_le_mul_left _ (le_trans (corner_slot_limit hp.large hq.large
      (by omega)) hw)))

theorem Peak.joint_large_descent (h : Peak p q z) (hz : 27≤z) (hc : ¬Nat.Prime z)
    (hs : (test p q z).oneSided (a (z-1)+2))
    (hh : a (z-1)<2*(slots p q z+1))
    (he : 4*jointCore p q z^2≤a (z-1)) :
    FailedComposite p q z ∧ Earlier (p*q*z) :=
  h.test_descent (by omega) hc fun hf=>Nat.not_lt_of_ge he (h.joint_large hz hs hf hh)

end A211384Rounding
#print axioms A211384Rounding.joint_core_dvd
#print axioms A211384Rounding.joint_core_pos
#print axioms A211384Rounding.joint_cancel
#print axioms A211384Rounding.Peak.joint_large
#print axioms A211384Rounding.Peak.joint_large_descent
