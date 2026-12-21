import A211384Track22FiniteJointLossMildGapTwo

/-!
# Two predecessor doublings after a pair of projected rows
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem Peak.joint_mild_gap_hold (h : Peak 2 q z) (hz : 27≤z)
    (hs : (test 2 q z).oneSided (a (z-1)+2)) (hf : (test 2 q z).fits (a (z-1)+2))
    (hh : a (z-1)<2*(slots 2 q z+1))
    (hd : Q 2 z*a (z-1)<6*Q 2 (z-1))
    (hq : 31≤q) (hi : 2< i) (hj : 3*i+6≤6*(z-1)) :
    a (z-1)^4*a i^2<1008*a (q*z) := by
  have h₀ := (h.area_short hz hs hf hh).fall (h.crossing (by omega))
    (by have := step_base_size (by omega : 26≤z);omega) hd
  have h₁ := Nat.mul_le_mul_right z hq
  have h₂ := Nat.le_mul_of_pos_left (q*z) (by decide : 0<2)
  rw [←Nat.mul_assoc] at h₂
  have h₃ := h.before.span_cover (by decide : 0<2) (by decide : 0<3) (by decide)
    hi (by omega : 0< i) (by omega : i≤2*(z-1)) (by omega : i≤3*(z-1))
    (by omega : 3*i+2*3≤7*(z-1)) (by omega) (by omega)
  have h₄ : a i^2≤a (7*(z-1))*a (z-1) := by
    rw [Nat.pow_two]
    exact le_trans h₃ (Nat.mul_le_mul_right _ (term_mono (by omega)))
  have h₅ := h.before.repeat_odd (by omega : 1<z-1) (by decide : 0<7) (by decide)
    (m:=2) (v:=q*z-1) (by change 4*(8*(z-1))≤_;omega) (by omega)
  have h₆ := slot_gcd h
  have h₇ : a (z-1)^2≤12*Q 2 (z-1) := by
    rw [Nat.pow_two]
    have h₈ := Nat.mul_le_mul_right (a (z-1)) (by omega : a (z-1)≤2*Q 2 z)
    rw [Nat.mul_assoc] at h₈
    omega
  have h₈ := Nat.mul_le_mul (Nat.pow_le_pow_left h₇ 2) h₄
  apply lt_of_le_of_lt (le_trans (le_of_eq (by ring)) h₈)
  have h₉ := Nat.mul_le_mul_right (a (z-1)) h₅
  rw [Nat.mul_comm (a (q*z-1))] at h₉
  exact lt_of_le_of_lt (le_trans (le_of_eq (by ring)) (Nat.mul_le_mul_left (12^2) h₉))
    (lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left (h₀.jump h) (by decide : 0<12^2)) (le_of_eq (by ring)))

end A211384Rounding
#print axioms A211384Rounding.Peak.joint_mild_gap_hold
