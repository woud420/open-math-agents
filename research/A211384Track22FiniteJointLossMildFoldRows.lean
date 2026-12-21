import A211384Track22FiniteJointLossMildFoldTotal

/-!
# Retaining the unused deletion denominators
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem JointOrbit.mild_fold_rows (o : JointOrbit (5*x) 5 r s t u v) (hx : 0<x) :
    JointFoldRow x r ∧ JointFoldRow x s ∧ JointFoldRow x t ∧ JointFoldRow x u ∧
      JointFoldRow x v := by
  have hr := o.hr
  have hs := o.hs
  have ht := o.ht
  have hu := o.hu
  have hv := o.hv
  have h₁ := odd_prime_not_even (joint_orbit_factor o.fr).prime (by omega)
  have h₂ := odd_prime_not_even (joint_orbit_factor o.fs).prime (by omega)
  have h₃ := odd_prime_not_even (joint_orbit_factor o.ft).prime (by omega)
  have h₄ := odd_prime_not_even (joint_orbit_factor o.fu).prime (by omega)
  obtain ⟨y,hy,he⟩ := o.decomp
  have he := Nat.mul_left_cancel (by decide : 0<5) he
  have h₅ : 2000≤x/v := by
    rw [he,show r*(s*(t*(u*(v*y))))=v*(r*(s*(t*(u*y)))) by ac_rfl,
      Nat.mul_div_cancel_left _ (by omega)]
    exact le_trans (by decide : 2000≤7*(9*(11*13)))
      (Nat.mul_le_mul (by omega) (Nat.mul_le_mul (by omega) (Nat.mul_le_mul (by omega)
        (le_trans (by omega) (Nat.le_mul_of_pos_right _ hy)))))
  obtain ⟨hr',hs',ht',hu',hv'⟩ := o.mild11_rungs hx
  exact ⟨⟨hr'.1,le_trans h₅ (Nat.div_le_div_left (by omega) (by omega))⟩,
    ⟨hs'.1,le_trans h₅ (Nat.div_le_div_left (by omega) (by omega))⟩,
    ⟨ht'.1,le_trans h₅ (Nat.div_le_div_left (by omega) (by omega))⟩,
    ⟨hu'.1,le_trans h₅ (Nat.div_le_div_left (by omega) (by omega))⟩,⟨hv'.1,h₅⟩⟩

theorem joint_fold_rewrite (x i : Nat) :
    jointMildQ 5 2 x i*jointFoldBase x i=jointFold x i := by
  unfold jointMildQ jointFold jointFoldBase
  rw [quot,←Nat.mul_assoc]

end A211384Rounding
#print axioms A211384Rounding.JointOrbit.mild_fold_rows
#print axioms A211384Rounding.joint_fold_rewrite
