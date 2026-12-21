import A211384Track22FiniteJointLossMildCapCross

/-!
# Three shifts cannot be paid by two low centers
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem joint_cap_square {K A B E X Y U V R S : Nat}
    (hk : 216*K^2<Y^3)
    (h₁ : Y*X<6*U) (h₂ : Y*U<6*A) (h₃ : Y*B<6*V)
    (h₄ : A*V*E≤R*X*B) (h₅ : R≤K*S) (h₆ : S≤K*E) (hp : 0<E) : False := by
  have hy : 0<Y := by by_contra! he;have := Nat.eq_zero_of_le_zero he;subst Y;simp at hk
  have hc := Nat.mul_lt_mul_of_pos_left h₁ hy
  rw [Nat.mul_left_comm Y 6] at hc
  have hd := lt_trans hc (Nat.mul_lt_mul_of_pos_left h₂ (by decide : 0<6))
  have he := lt_of_le_of_lt (Nat.mul_le_mul_right _ hd.le) (Nat.mul_lt_mul_of_pos_left h₃ (by omega))
  have hf := le_trans h₄ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (le_trans h₅ (Nat.mul_le_mul_left _ h₆))))
  have hg := lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right he hp) (le_trans (le_of_eq (show _=216*(A*V*E) by ring))
    (Nat.mul_le_mul_left _ hf))
  exact Nat.not_lt_of_ge (le_trans (le_of_eq (by ring)) (le_trans
    (Nat.mul_le_mul_right (B*X*E) hk.le) (le_of_eq (by ring)))) hg

theorem Peak.joint_cap_power (h : Peak 2 q z) (hz : 27≤z)
    (hs : (test 2 q z).oneSided (a (z-1)+2)) (hf : (test 2 q z).fits (a (z-1)+2))
    (hh : a (z-1)<2*(slots 2 q z+1))
    (ho : ¬2∣z) (hc : z.primeFactors.card≤6) :
    216*Q 2 z^2<a (z-1)^3 := by
  have ha := joint_mild_gap_large (h.high_slot (by omega) hs hf hh).1
  exact lt_of_le_of_lt (Nat.mul_le_mul_right _ (le_trans (by decide : 216≤1008^3)
    (Nat.pow_le_pow_left ha 3))) (h.joint_orbit_power hz hs hf hh ho hc)

end A211384Rounding
#print axioms A211384Rounding.joint_cap_square
#print axioms A211384Rounding.Peak.joint_cap_power
