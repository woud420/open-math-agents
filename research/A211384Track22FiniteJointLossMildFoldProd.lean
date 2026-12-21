import A211384Track22FiniteJointLossMildFoldRows

/-!
# From the projected product back to the doubled term
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem JointOrbit.mild_fold_prod (o : JointOrbit (5*x) 5 r s t u v) (hx : 0<x)
    (hm : a (5*x)=modulus (5*x)) (ha : a (2*(5*x))=modulus (2*(5*x))) :
    a (2*(5*x))*(jointFoldBase x r*jointFoldBase x s*jointFoldBase x t*
      jointFoldBase x u*jointFoldBase x v)≤
    jointFold x r*jointFold x s*jointFold x t*jointFold x u*jointFold x v*a (2*x) := by
  have h₁ := o.hr
  have h₂ := o.hs
  have h₃ := o.ht
  have h₄ := o.hu
  have h₅ := o.hv
  have h₆ := joint_mild_cover (joint_orbit_factor o.fp).prime twoPrime hx hm ha
  rw [o.hset,Finset.erase_insert (by simp;omega)] at h₆
  repeat rw [Finset.prod_insert (by simp;omega)] at h₆
  rw [Finset.prod_singleton] at h₆
  apply le_trans (Nat.mul_le_mul_right _ h₆)
  repeat rw [←joint_fold_rewrite]
  exact le_of_eq (by ac_rfl)

theorem JointOrbit.mild_fold_ready (o : JointOrbit (5*x) 5 r s t u v)
    (hx : 0<x) (hm : a (5*x)=modulus (5*x)) (ha : a (2*(5*x))=modulus (2*(5*x)))
    (ht : JointFoldPaid x r s t u v) :
    8*a (2*(5*x))≤a (5*x-1)^3 := by
  obtain ⟨hr,hs,ht',hu,hv⟩ := o.mild_fold_rows hx
  have hp := Nat.mul_pos (Nat.mul_pos (lt_of_lt_of_le (by decide : 0<8) hr.large)
    (lt_of_lt_of_le (by decide : 0<8) hs.large)) (lt_of_lt_of_le (by decide : 0<8) ht'.large)
  have h₁ : 8≤jointFoldBase x u*jointFoldBase x v :=
    le_trans hu.large (Nat.le_mul_of_pos_right _ (lt_of_lt_of_le (by decide : 0<8) hv.large))
  apply Nat.le_of_mul_le_mul_right _ hp
  exact le_trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ h₁))
    (le_trans (le_of_eq (by ac_rfl)) (le_trans (o.mild_fold_prod hx hm ha) ht))

end A211384Rounding
#print axioms A211384Rounding.JointOrbit.mild_fold_prod
#print axioms A211384Rounding.JointOrbit.mild_fold_ready
