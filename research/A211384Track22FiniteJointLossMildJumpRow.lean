import A211384Track22FiniteJointLossMildJump

/-!
# The rounded quotient still transfers one binary drop
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem Peak.joint_jump_row (h : Peak 2 q z) (hz : 2869≤z) (hr : JointOrbitPoint z 5)
    (hq : 41≤q) (he : 5*x=z) (hd : 5*d≤q*x) (hl : q*x<5*d+5)
    (hj : a (q*x)≤43690*a (5*d)) :
    a (2*d)≤Q 2 z*(a d*43690) := by
  have hh := Nat.mul_le_mul_right x hq
  have hd' : 1<d := by clear * - hh hz he hl;omega
  have h₁ := h.joint_orbit_point hr
  have hx : z/5=x := by rw [←he,Nat.mul_div_cancel_left _ (by decide : 0<5)]
  unfold jointOrbitTerm at h₁
  rw [hx] at h₁
  have h₂ := h.before.origin_join (by decide : 0<2) hd' (by decide : 0<5)
    (.inr (by decide)) (le_refl _) (Nat.mul_le_mul_left 2 hd) h₁.1
  have h₃ := le_trans h₂ (le_trans h₁.2 (Nat.mul_le_mul_left _ hj))
  have h₄ : Q 2 d≤Q 2 z*43690 := by
    apply Nat.le_of_mul_le_mul_right _ (positive (by clear * - hd';omega : 0<5*d))
    exact le_trans h₃ (le_of_eq (Nat.mul_assoc ..).symm)
  rw [←quot]
  exact le_trans (Nat.mul_le_mul_right _ h₄) (le_of_eq (by ac_rfl))

theorem joint_jump_forty {K A Y B X V W T : Nat} (hw : 0<W) (ht : 64^3*K^3<T)
    (ha : T≤K*A) (hb : A*X*W≤V*Y*B) (hc : Y*B<6*X) (he : V≤K*(K*(W*43690))) :
    False :=
by
  have h₁ := Nat.mul_lt_mul_of_pos_left hc hw
  have hk : 0<K := by by_contra! hg;rw [Nat.eq_zero_of_le_zero hg,Nat.zero_mul] at ha;omega
  have h₂ := Nat.mul_lt_mul_of_pos_left h₁ (Nat.mul_pos (Nat.mul_pos hk hk) (by decide : 0<43690))
  have h₃ := le_trans hb (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ he))
  have h₄ : A<(6*43690)*(K*K) := by
    apply Nat.lt_of_mul_lt_mul_right _ (a:=X*W)
    exact lt_of_le_of_lt (le_trans (le_of_eq (by ring)) h₃)
      (lt_of_le_of_lt (le_of_eq (by ring)) (lt_of_lt_of_le h₂ (le_of_eq (by ring))))
  exact Nat.not_lt_of_ge (le_trans ha (le_trans (Nat.mul_le_mul_left _ h₄.le)
    (le_trans (le_of_eq (by ring)) (Nat.mul_le_mul_right (K^3) (by decide : 6*43690≤64^3))))) ht

end A211384Rounding
#print axioms A211384Rounding.Peak.joint_jump_row
#print axioms A211384Rounding.joint_jump_forty
