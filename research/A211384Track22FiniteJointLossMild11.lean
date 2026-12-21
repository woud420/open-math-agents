import A211384Track22FiniteJointLossMild7Descent

/-!
# Interpolating two early projections with a binary predecessor lift
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem Peak.joint_mild11_low (h : Peak 2 q z) (hz : 27≤z)
    (hs : (test 2 q z).oneSided (a (z-1)+2)) (hf : (test 2 q z).fits (a (z-1)+2))
    (hh : a (z-1)<2*(slots 2 q z+1))
    (hd : Q 2 z*a (z-1)<6*Q 2 (z-1))
    (hm : 0<m) (ho : ¬2∣m) (he : 2*m<q)
    (hp : a i*a j≤a (z-1)*a (m*(z-1))) :
    Q 2 z*a (z-1)*(a i*a j)<42*a (q*z) := by
  have h₁ := (h.area_short hz hs hf hh).fall (h.crossing (by omega))
    (by have := step_base_size (by omega : 26≤z);omega) hd
  have h₂ := Nat.mul_lt_mul_of_pos_right he (by omega : 0<z)
  have h₃ := Nat.mul_le_mul_left m (show z-1≤z by omega)
  rw [Nat.mul_assoc] at h₂
  have h₄ := Nat.le_mul_of_pos_left (q*z) (by decide : 0<2)
  rw [←Nat.mul_assoc] at h₄
  have h₅ := h.before.origin_join (by decide : 0<2) (by omega : 1<z-1) hm
    (.inr ho) (le_refl _) (by omega : 2*(m*(z-1))≤q*z-1) (by omega)
  have h₆ := Nat.mul_le_mul hd.le hp
  have h₇ := Nat.mul_lt_mul_of_pos_left (h₁.jump h) (by decide : 0<6)
  rw [←Nat.mul_assoc 6 7] at h₇
  exact lt_of_le_of_lt (le_trans h₆ (le_trans (le_of_eq (by ac_rfl))
    (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ h₅)))) h₇

theorem Peak.joint_mild11_shift (h : Peak 2 q z) (hz : 27≤z)
    (hs : (test 2 q z).oneSided (a (z-1)+2)) (hf : (test 2 q z).fits (a (z-1)+2))
    (hh : a (z-1)<2*(slots 2 q z+1))
    (hd : Q 2 z*a (z-1)<6*Q 2 (z-1))
    (hm : 0<m) (ho : ¬2∣m) (he : 2*m<q)
    (hk : 0<k) (hb : 0<b) (hw : ¬2∣k ∨ ¬2∣b)
    (hi : k< i) (hj : 0<j) (hi' : i≤k*(z-1)) (hj' : j≤b*(z-1))
    (hx : b*i+k*b≤m*(z-1)) (hy : k*j+k*b≤m*(z-1)) :
    Q 2 z*a (z-1)*(a i*a j)<42*a (q*z) := by
  have h₁ := Nat.mul_lt_mul_of_pos_right (show m<q by omega) (by omega : 0<z)
  have h₂ := Nat.mul_le_mul_left m (show z-1≤z by omega)
  have h₃ := Nat.le_mul_of_pos_left (q*z) (by decide : 0<2)
  rw [←Nat.mul_assoc] at h₃
  apply h.joint_mild11_low hz hs hf hh hd hm ho he
  rw [Nat.mul_comm (a (z-1))]
  exact le_trans (h.before.span_cover hk hb hw hi hj hi' hj' hx hy (by omega))
    (Nat.mul_le_mul_right _ (term_mono (by omega)))

end A211384Rounding
#print axioms A211384Rounding.Peak.joint_mild11_low
#print axioms A211384Rounding.Peak.joint_mild11_shift
