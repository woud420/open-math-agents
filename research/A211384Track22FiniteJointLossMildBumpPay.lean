import A211384Track22FiniteJointLossMildBumpNineteen

/-!
# Two transfers across the divisor 25
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem joint_bump_pay {K A Y B X V W T : Nat} (hw : 0<W) (ht : 64^3*K^3<T)
    (ha : T≤K*A) (hb : A*X*W≤V*Y*B) (hc : Y*B<6*X) (he : V≤K*(K*W)) : False := by
  have h₀ := Nat.mul_lt_mul_of_pos_left hc hw
  have h₂ : A<6*(K*K) := by
    apply Nat.lt_of_mul_lt_mul_right _ (a:=X*W)
    have hk : 0<K := by
      by_contra! hk
      have h₃ := Nat.eq_zero_of_le_zero hk
      rw [h₃,Nat.zero_mul] at ha
      omega
    have h₃ := Nat.mul_lt_mul_of_pos_left h₀ (Nat.mul_pos hk hk)
    have h₄ := le_trans hb (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ he))
    exact lt_of_le_of_lt (le_trans (le_of_eq (by ring)) h₄)
      (lt_of_le_of_lt (le_of_eq (by ring)) (lt_of_lt_of_le h₃ (le_of_eq (by ring))))
  have h₃ := Nat.mul_le_mul_right (K^3) (by decide : 6≤64^3)
  exact Nat.not_lt_of_ge (le_trans ha (le_trans (Nat.mul_le_mul_left _ h₂.le)
    (le_trans (le_of_eq (by ring)) h₃))) ht

theorem Peak.joint_bump_start (h : Peak 2 q z) (h₀ : 2869≤z)
    (hr : JointOrbitPoint z 25) (hq : 41≤q) :
    a (3*z+8)≤Q 2 z*jointOrbitTerm q z 25 := by
  have dr := hr.ind
  have h₁ := Nat.mul_le_mul_right (z/25) hq
  exact le_trans (term_mono (by linarith only [h₀,dr,h₁] : 3*z+8≤2*(q*(z/25))))
    (h.joint_orbit_point hr).2

end A211384Rounding
#print axioms A211384Rounding.joint_bump_pay
#print axioms A211384Rounding.Peak.joint_bump_start
