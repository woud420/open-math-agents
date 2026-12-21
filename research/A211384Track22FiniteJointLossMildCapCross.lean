import A211384Track22FiniteJointLossMildCapEight

/-!
# Low-to-high and high-to-low transfers between odd multiples
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem Peak.joint_cap_cross (h : Peak 2 q z) (hz : 27≤z)
    (hd : Q 2 z*a (z-1)<6*Q 2 (z-1)) (hr : JointOrbitPoint z r)
    (hb : ¬2∣b) (hm : i≤b*(z-1)) (hk : b*(z-1)≤q*(z/r)) :
    a (z-1)*a i<6*jointOrbitTerm q z r := by
  have h₁ := h.joint_orbit_point hr
  have h₂ := le_trans (h.before.origin_join (by decide : 0<2) (by omega : 1<z-1)
    (by omega : 0<b) (.inr hb) hm (Nat.mul_le_mul_left _ hk) h₁.1) h₁.2
  apply Nat.lt_of_mul_lt_mul_left _ (a:=Q 2 z)
  rw [←Nat.mul_assoc]
  by_cases hi : i=0
  · subst i
    rw [show a 0=0 by decide,Nat.mul_zero]
    exact Nat.mul_pos (q_pos (by decide) (by omega)) (Nat.mul_pos (by decide) (hr.term h))
  exact lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right hd (positive (by omega : 0< i)))
    (by rw [Nat.mul_assoc,Nat.mul_left_comm (Q 2 z) 6];exact Nat.mul_le_mul_left 6 h₂)

theorem Peak.joint_cap_between (h : Peak 2 q z) (hz : 27≤z)
    (hd : Q 2 z*a (z-1)<6*Q 2 (z-1)) (hr : JointOrbitPoint z r)
    (hb : ¬2∣b) (hm : q*(z/r)≤b*(z-1)) (hk : 2*(b*(z-1))≤ i)
    (hl : i<2*q*z) (hj : j≤2*(q*(z/r))) :
    a (z-1)*a j<6*a i := by
  have h₁ := h.joint_orbit_point hr
  have h₂ := h.before.origin_join (by decide : 0<2) (by omega : 1<z-1)
    (by omega : 0<b) (.inr hb) hm hk hl
  have h₃ := le_trans (term_mono hj) h₁.2
  have h₄ := Nat.mul_lt_mul_of_pos_right hd (hr.term h)
  apply lt_of_le_of_lt (Nat.mul_le_mul_left _ h₃)
  rw [←Nat.mul_assoc,Nat.mul_comm (a (z-1))]
  exact lt_of_lt_of_le h₄ (by rw [Nat.mul_assoc];exact Nat.mul_le_mul_left _ h₂)

end A211384Rounding
#print axioms A211384Rounding.Peak.joint_cap_cross
#print axioms A211384Rounding.Peak.joint_cap_between
