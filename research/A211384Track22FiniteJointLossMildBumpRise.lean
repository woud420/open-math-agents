import A211384Track22FiniteJointLossMildBumpThird

/-!
# The upper bound on the lower third forces a large tripling
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem joint_bump_rise {K X Y V T : Nat} (ha : Y^2<X)
    (h₁ : (64*(K*X))^3*T≤Y^10) (h₂ : X^2≤V*T) (hk : 0<K) :
    64^3*K^3<V := by
  apply Nat.lt_of_mul_lt_mul_right _ (a:=Y^10)
  have h₃ := Nat.mul_lt_mul_of_pos_left (Nat.pow_lt_pow_left ha (by decide : 5≠0))
    (Nat.mul_pos (by decide : 0<64^3) (Nat.pow_pos (n:=3) hk))
  have h₄ := Nat.mul_le_mul_left ((64*(K*X))^3) h₂
  have h₅ := Nat.mul_le_mul_left V h₁
  exact lt_of_le_of_lt (le_of_eq (by ring)) (lt_of_lt_of_le h₃
    (le_trans (le_of_eq (by ring)) (le_trans h₄ (le_trans (le_of_eq (by ring)) h₅))))


theorem Peak.joint_bump_rise (h : Peak 2 q z) (hz : 27≤z)
    (hs : (test 2 q z).oneSided (a (z-1)+2)) (hf : (test 2 q z).fits (a (z-1)+2))
    (hh : a (z-1)<2*(slots 2 q z+1))
    (ho : ¬2∣z) (hc : z.primeFactors.card≤6) (h₅ : 5∣z) :
    64^3*Q 2 z^3<a (3*z+8) := by
  have hm := h.joint_bump_third hz hs hf hh ho hc h₅ (by omega : 3*((z+2)/3)≤z+2) (by omega)
  have h₁ := h.modulus_square_high hz hs hf hh
  have hq := h.pair.right.large
  rw [←(h.step_resets (by omega) (by omega) hs hf).1] at h₁
  rw [←quot] at hm
  exact A211384Rounding.joint_bump_rise h₁ hm
    (h.before.joint_cap_ceil hz (Nat.mul_le_mul_right _ (by omega))) (q_pos (by decide) (by omega))

end A211384Rounding
#print axioms A211384Rounding.Peak.joint_bump_rise
