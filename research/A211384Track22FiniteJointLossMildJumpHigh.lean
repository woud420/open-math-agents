import A211384Track22FiniteJointLossMildJumpCoarse

/-!
# A reset near the first deletion has a large term
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem Peak.joint_jump_high (h : Peak 2 q z) (hz : 27≤z)
    (hd : Q 2 z*a (z-1)<6*Q 2 (z-1)) (h₅ : 5∣z) (hq : 41≤q)
    (he : a (q*(z/5))≤1458*a d) :
    a (z-1)*a (7*(z-1))<8748*a d := by
  have hp : JointOrbitPoint z 5 := ⟨h₅,by decide,by decide⟩
  have hz' : z-1+1=z := by clear * - hz;omega
  have h₁ := Nat.mul_le_mul_right (z/5) hq
  have h₂ := h.joint_cap_cross hz hd hp (b:=7) (by decide) (le_refl _)
    (by linarith only [h₁,hz',hz,hp.ind])
  exact lt_of_lt_of_le h₂ (le_trans (Nat.mul_le_mul_left 6 he)
    (le_of_eq (Nat.mul_assoc ..).symm))

theorem Peak.joint_jump_binary (h : Peak 2 q z) (hz : 27≤z)
    (hd : Q 2 z*a (z-1)<6*Q 2 (z-1)) (h₅ : 5∣z) (hq : 41≤q)
    (he : a (q*(z/5))≤1458*a d) :
    Q 2 z*a (z-1)^2*a (3*(z-1))<52488*a d := by
  have h₀ := h.joint_jump_high hz hd h₅ hq he
  have h₁ := h.before.origin_join (by decide : 0<2) (by clear * - hz;omega : 1<z-1)
    (by decide : 0<3) (.inr (by decide)) (le_refl _)
    (by clear * - hz;omega : 2*(3*(z-1))≤7*(z-1))
    (by have := Nat.mul_le_mul_right z hq;rw [Nat.mul_assoc];clear * - this hz;omega)
  have h₂ := Nat.mul_le_mul_right (a (3*(z-1))) hd.le
  have h₃ := le_trans h₂ (le_trans (le_of_eq (by rw [Nat.mul_assoc])) (Nat.mul_le_mul_left 6 h₁))
  have h₄ := Nat.mul_le_mul_left (a (z-1)) h₃
  rw [Nat.mul_left_comm (a (z-1)) 6] at h₄
  exact lt_of_le_of_lt (le_trans (le_of_eq (by ring)) h₄)
    (lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left h₀ (by decide : 0<6))
    (le_of_eq (Nat.mul_assoc ..).symm))

end A211384Rounding
#print axioms A211384Rounding.Peak.joint_jump_binary
