import A211384Track22FiniteJointLossMildGapHigh

/-!
# Pairing prime deletions above and below twice one fifth
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

def jointFold (x i : Nat) := a (10*(x/i))
def jointFoldBase (x i : Nat) := a (2*(x/i))

structure JointFoldRow (x i : Nat) : Prop where
  dvd : i∣x
  high : 2000≤x/i

theorem JointFoldRow.pos (h : JointFoldRow x i) (hx : 0<x) : 0< i :=
  Nat.pos_of_dvd_of_pos h.dvd hx

theorem JointFoldRow.smaller (hi : JointFoldRow x i) (hj : JointFoldRow x j)
    (hx : 0<x) (hm : 5*j≤k*i) :
    10*(x/i)≤k*(2*(x/j)) := by
  apply Nat.le_of_mul_le_mul_right _ (Nat.mul_pos (hi.pos hx) (hj.pos hx))
  calc
   _ = 2*((5*j)*(i*(x/i))) := by ring
   _ ≤ 2*((k*i)*(j*(x/j))) := by
     rw [Nat.mul_div_cancel' hi.dvd,Nat.mul_div_cancel' hj.dvd]
     exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hm)
   _ = _ := by ac_rfl

theorem JointFoldRow.larger (hi : JointFoldRow x i)
    (hm : 10*m<b*i) (hk : k*m≤2000) :
    m*(10*(x/i))+k*m≤b*x := by
  have h₁ := Nat.mul_le_mul_right (x/i) hm
  rw [Nat.succ_mul,Nat.mul_comm 10,Nat.mul_assoc,Nat.mul_assoc,Nat.mul_div_cancel' hi.dvd] at h₁
  have := hi.high
  omega

theorem Prior.joint_fold_pair (h : Prior n) (hx : 0<x) (hn : b*x≤n)
    (hi : JointFoldRow x i) (hj : JointFoldRow x j) (hd : JointFoldRow x d)
    (hk : 0<k) (hm : 0<m) (ho : ¬2∣k ∨ ¬2∣m)
    (h₁ : 5*d≤k*i) (h₂ : 5*d≤m*j) (h₃ : 10*m<b*i) (h₄ : 10*k<b*j)
    (h₅ : k*m≤2000) :
    jointFold x i*jointFold x j≤a (b*x-1)*jointFoldBase x d := by
  have hh := Nat.le_mul_of_pos_right k hm
  have hl := hi.high
  have hv := hj.high
  exact h.span_cover hk hm ho (by omega : k<10*(x/i)) (by omega : 0<10*(x/j))
    (hi.smaller hd hx h₁) (hj.smaller hd hx h₂)
    (hi.larger h₃ h₅) (by rw [Nat.mul_comm k m];exact hj.larger h₄ (by rw [Nat.mul_comm m k];exact h₅)) hn

end A211384Rounding
#print axioms A211384Rounding.Prior.joint_fold_pair
