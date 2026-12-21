import A211384Track22FiniteJointLossMild7

/-!
# An interior copy of the predecessor after multiplication by three
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem Peak.joint_mild7_low (h : Peak 2 7 z) (hz : 27≤z)
    (hs : (test 2 7 z).oneSided (a (z-1)+2)) (hf : (test 2 7 z).fits (a (z-1)+2))
    (hh : a (z-1)<2*(slots 2 7 z+1))
    (hd : Q 2 z*a (z-1)<6*Q 2 (z-1)) (he : z=5*x) :
    Q 2 z*a (2*x)*a (7*x)*a (z-1)^2<42*a (7*z)*a x := by
  have h₁ := (h.area_short hz hs hf hh).fall (h.crossing (by omega))
    (by have := step_base_size (by omega : 26≤z);omega) hd
  have h₂ := h.before.origin_join (by decide : 0<2) (by omega : 1<z-1)
    (by decide : 0<3) (.inr (by decide)) (by omega : 2*(7*x)≤3*(z-1))
    (by omega : 2*(3*(z-1))≤7*z-1) (by omega)
  have h₃ := h.before.row (by decide : 0<2) (by decide : 0<7) (by omega : 1<x)
    (.inr (by decide)) (by omega)
  have h₄ := Nat.mul_le_mul_right (a (7*x)) h₃
  rw [quot] at h₄
  have h₆ := Nat.mul_lt_mul_of_pos_right hd (positive (by omega : 0<2*(7*x)))
  have h₇ := Nat.mul_lt_mul_of_pos_left (h₁.jump h) (by decide : 0<6)
  rw [←Nat.mul_assoc 6 7] at h₇
  have h₈ : Q 2 z*a (z-1)^2*a (2*(7*x))<42*a (7*z) := by
    apply lt_of_le_of_lt _ h₇
    exact le_trans (le_of_eq (by rw [Nat.pow_two];ac_rfl)) (le_trans
      (Nat.mul_le_mul_right (a (z-1)) h₆.le) (le_trans
        (le_of_eq (by ac_rfl)) (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ h₂))))
  have h₉ := Nat.mul_lt_mul_of_pos_right h₈ (positive (by omega : 0<x))
  have h₁₀ := Nat.mul_le_mul_right (a x) h₄
  rw [Nat.mul_right_comm,quot] at h₁₀
  exact lt_of_le_of_lt (le_trans (le_of_eq (by ac_rfl)) (le_trans
    (Nat.mul_le_mul_left (Q 2 z*a (z-1)^2) h₁₀) (le_of_eq (by ac_rfl)))) h₉

end A211384Rounding
#print axioms A211384Rounding.Peak.joint_mild7_low
