import A211384Track22FiniteJointLossMildCapThird

/-!
# A large tripling near z
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem Prior.joint_cap_ceil (h : Prior n) (hz : 27≤z) (hn : 4*z≤n) :
    a z^2≤a (3*z+8)*a ((z+2)/3) := by
  rw [Nat.pow_two]
  exact le_trans (h.span_cover (by decide : 0<3) (by decide : 0<3) (by decide)
    (by omega : 3<z) (by omega : 0<z) (by omega : z≤3*((z+2)/3)) (by omega)
    (by omega : 3*z+3*3≤3*z+9) (by omega) (by omega))
    (Nat.mul_le_mul_right _ (term_mono (by omega)))

theorem joint_cap_rise {K X Y V T : Nat} (ha : Y^2<X)
    (h₁ : (64*(K*X))^2*T≤Y^7) (h₂ : X^2≤V*T) (hk : 0<K) :
    4096*(K^2*Y)<V := by
  apply Nat.lt_of_mul_lt_mul_right _ (a:=Y^7)
  have h₃ := Nat.mul_lt_mul_of_pos_left (Nat.pow_lt_pow_left ha (by decide : 4≠0))
    (Nat.mul_pos (by decide : 0<4096) (Nat.pow_pos (n:=2) hk))
  have h₄ := Nat.mul_le_mul_left ((64*(K*X))^2) h₂
  have h₅ := Nat.mul_le_mul_left V h₁
  exact lt_of_le_of_lt (le_of_eq (by ring)) (lt_of_lt_of_le h₃
    (le_trans (le_of_eq (by ring)) (le_trans h₄ (le_trans (le_of_eq (by ring)) h₅))))

end A211384Rounding
#print axioms A211384Rounding.Prior.joint_cap_ceil
#print axioms A211384Rounding.joint_cap_rise
