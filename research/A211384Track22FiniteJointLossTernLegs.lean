import A211384Track22FiniteJointLossTernDual

/-!
# Two comparisons with different centres
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem Prior.joint_tern_legs (h : Prior n) (hn : 3*x≤n)
    (hr : JointTern x r) (hs : JointTern x s) (ht : JointTern x t)
    (hk : 0<k) (hm : 0<m) (ho : ¬2∣k ∨ ¬2∣m)
    (h₁ : 3*t≤k*r) (h₂ : 3*t≤m*s)
    (h₃ : 2*m<r) (h₄ : 2*k<s) (h₅ : k*m≤300)
    (hl : 800≤jointTern x r) (hv : 800≤jointTern x s) :
    a (3*jointTern x r)*a (3*jointTern x s)≤a (3*x-1)*a (jointTern x t) := by
  have h₆ := Nat.mul_le_mul_right (jointTern x r) h₃
  have h₇ := Nat.mul_le_mul_right (jointTern x s) h₄
  rw [Nat.succ_mul,Nat.mul_assoc,hr.eq] at h₆
  rw [Nat.succ_mul,Nat.mul_assoc,hs.eq] at h₇
  have := Nat.le_mul_of_pos_right k hm
  exact h.span_cover hk hm ho (by omega) (by omega) (hr.move ht h₁) (hs.move ht h₂)
    (by rw [Nat.mul_left_comm];omega) (by rw [Nat.mul_left_comm];omega) hn

end A211384Rounding
#print axioms A211384Rounding.Prior.joint_tern_legs
