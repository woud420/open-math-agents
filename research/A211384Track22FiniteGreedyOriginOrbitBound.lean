import A211384Track22FiniteGreedyOriginOrbitBill

/-!
# Uniform lower bound for the aggregate exit demand of each deletion
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem origin_orbit_budget (hz : 129≤z) (hh : 72≤jointBits z) :
    (2*(originRate z^(primeRows z).card*z^originRateCut z*
      originOrbitSpan (Nat.lcmUpto (originRateCut z)) z^4))^originCapPower z ≤
        2^originCapLevel z := by
  have hz' : 1<z := by omega
  have hv := origin_cap_budget hh (origin_cap_depth hz' hh).1
    (origin_row_count hz' (by omega)) (Nat.div_mul_le_self _ _) (Nat.div_mul_le_self _ _)
  have hx := (joint_bits_lower hz' (by omega)).2.2.1
  have ht : originOrbitSpan (Nat.lcmUpto (originRateCut z)) z^4 ≤
      Nat.lcmUpto (originRateCut z) ^ (16*jointLog z) := by
    rw [originOrbitSpan,←Nat.pow_mul]
    apply Nat.pow_le_pow_right (Nat.lcmUpto_pos _)
    have h₁ := (Nat.le_log2 (by omega : z≠0)).mp (Nat.le_refl _)
    have h₂ := (Nat.pow_le_pow_iff_right (by decide : 1<(2:Nat))).mp (le_trans h₁ hx)
    have h₃ := (origin_cap_depth hz' hh).1
    omega
  apply le_trans (Nat.pow_le_pow_left (Nat.mul_le_mul_left _
    (Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hx _))
      (le_trans ht (Nat.pow_le_pow_left (tie_lcm_limit (originRateCut z)) _)))) _)
  rw [originRate,←Nat.pow_mul 2 _,←Nat.pow_mul 2 _,←Nat.pow_mul 2 _,←Nat.pow_add,←Nat.pow_add,
    ←Nat.pow_succ',←Nat.pow_mul]
  apply Nat.pow_le_pow_right (by decide)
  unfold originCapPower originRateCut originCapLevel originCapSide
  rw [Nat.succ_eq_add_one]
  convert hv using 1
  ring

theorem Peak.origin_orbit_bound (h : Peak p p z) (hz : 129≤z) (hn : ¬Nat.Prime z)
    (hs : (test p p z).oneSided (a (z-1)+2)) (hf : (test p p z).fits (a (z-1)+2))
    (hh : a (z-1)<2*(slots p p z+1)) (hu : 72≤jointBits z) (hi : i∈originCaps p z) :
    originRate z^(primeRows z).card*z^originRateCut z <
      originOrbit (Nat.lcmUpto (originRateCut z)) p z i := by
  have hp' := Nat.zero_lt_of_lt h.pair.left.large
  have ha := (h.step_resets (by omega) (by omega) hs hf).1
  have hl := h.origin_caps_two (by omega) hn hs hf
  have hv := h.before.origin_caps_margin (Nat.le_mul_of_pos_left _ (Nat.mul_pos hp' hp'))
    h.pair.left h.base ha hl hu
  have he := le_trans (Nat.mul_le_mul_right _ (origin_orbit_budget hz hu)) hv
  rw [←Nat.mul_pow,Nat.mul_assoc 2] at he
  have hx := (Nat.pow_le_pow_iff_left (by unfold originCapPower;omega : originCapPower z≠0)).mp he
  have hs' := h.origin_outside_bound hn ha (h.step_resets (by omega) (by omega) hs hf).2.1 hi
  have hv' : 0<originOrbitSpan (Nat.lcmUpto (originRateCut z)) z^4 := Nat.pow_pos
    (Nat.pow_pos (Nat.lcmUpto_pos _))
  have hm := Nat.le_of_dvd (Nat.mul_pos (origin_orbit_pos hp' (by omega : 0<z) _ i) hv')
    ((residual_spec (origin_outside_loss_pos hp' (by omega : 0<z) i)).mp (Nat.dvd_refl _))
  by_contra! hr
  have hw := Nat.mul_le_mul_right (originCapsGap p z)
    (le_trans hm (Nat.mul_le_mul_right _ hr))
  rw [Nat.mul_comm (originOutsideLoss ..)] at hw
  omega

end A211384Rounding
#print axioms A211384Rounding.origin_orbit_budget
#print axioms A211384Rounding.Peak.origin_orbit_bound
