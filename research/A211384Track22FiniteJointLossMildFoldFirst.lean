import A211384Track22FiniteJointLossMildFoldPair

/-!
# Combining paired costs for a separated first prime
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem joint_fold_mix {A Y R S T U V B C D : Nat} (ha : 0<A)
    (h₁ : R*S≤Y*B) (h₂ : T*U≤A*C) (h₃ : V*A^2≤Y^2*D) :
    R*S*T*U*V*A≤Y^3*(B*C*D) := by
  apply Nat.le_of_mul_le_mul_right _ ha
  exact le_trans (le_of_eq (by ring)) (le_trans (Nat.mul_le_mul (Nat.mul_le_mul h₁ h₂) h₃)
    (le_of_eq (by ring)))

theorem joint_fold_deep {A Y R S T U V B C D : Nat} (ha : 0<A)
    (h₁ : R*S≤A*B) (h₂ : T*U≤A*C) (h₃ : V*A^3≤Y^3*D) :
    R*S*T*U*V*A≤Y^3*(B*C*D) := by
  apply Nat.le_of_mul_le_mul_right _ (Nat.pow_pos (n:=2) ha)
  exact le_trans (le_of_eq (by ring)) (le_trans (Nat.mul_le_mul (Nat.mul_le_mul h₁ h₂) h₃)
    (le_of_eq (by ring)))

def JointFoldPaid (x r s t u v : Nat) :=
  jointFold x r*jointFold x s*jointFold x t*jointFold x u*jointFold x v*a (2*x)≤
    a (5*x-1)^3*(jointFoldBase x r*jointFoldBase x s*jointFoldBase x t)

theorem JointFoldPaid.swap {x r s t u v : Nat} (h : JointFoldPaid x r s t u v) :
    JointFoldPaid x r s t v u := by
  unfold JointFoldPaid at *
  exact le_trans (le_of_eq (by ac_rfl)) h

theorem Prior.joint_fold_first (h : Prior n) (hx : 0<x) (hn : 5*x≤n)
    (hr : JointFoldRow x r) (hs : JointFoldRow x s) (ht : JointFoldRow x t)
    (hu : JointFoldRow x u) (hv : JointFoldRow x v)
    (hr' : ¬2∣r) (ht' : ¬2∣t) (hu' : ¬2∣u)
    (hl : 7≤r) (hj : 11≤s) (hk : 13≤t) (hi : s<u) (he : t<u) (hg : u≤99)
    (ha : 5*r≤2*v) (hb : 11≤r ∨ 5*s≤3*u ∧ 10*s≤7*(u-1)) :
    JointFoldPaid x r s t u v := by
  have h' : 10*s≤(u-1)*r := by
    by_cases hh : 11≤r
    · have := Nat.mul_le_mul_left (u-1) hh
      omega
    have := Nat.mul_le_mul_left (u-1) hl
    rw [Nat.mul_comm 7] at hb
    omega
  have h₁ := h.joint_fold_five hx hn hr hu hs hl (by omega) hu' hg h' (by omega)
  have h₂ := h.joint_fold_close hx hn hs ht hj hk ht' (by omega)
  have h₃ := h.joint_fold_low hx hn hv hr hr' ha
  unfold JointFoldPaid
  exact le_trans (le_of_eq (by ring)) (le_trans (Nat.mul_le_mul
    (Nat.mul_le_mul h₁ h₂) h₃) (le_of_eq (by ring)))

end A211384Rounding
#print axioms A211384Rounding.Prior.joint_fold_first
