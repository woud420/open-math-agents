import A211384Track22StepBranch

/-!
# A quadratic bound on the available multiples
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}

theorem slots_swap (p q z : Nat) : slots q p z=slots p q z := by
  unfold slots G C L
  rw [Nat.mul_comm q p,Nat.gcd_comm,Nat.lcm_comm]

theorem Peak.step_branch (h : Peak p q z) (hz : 26≤z)
    (hs : (test p q z).oneSided (a (z-1)+2))
    (hf : (test p q z).fits (a (z-1)+2)) :
    StepBranch z (slots p q z) (multiplier (p*q*z)) := by
  rcases hs with hs|hs
  · exact h.step_branch_left hz hs hf
  have hh := h.symm.step_branch_left hz (by
    simp only [Test.second,Test.first,test,T,G,C,L] at hs ⊢
    rw [Nat.mul_comm q p,Nat.gcd_comm (Q q z),Nat.lcm_comm (a (q*z)),
      Nat.mul_comm (Q q (z-1))]
    exact hs) (by
    simp only [Test.fits,test,T,G,C,L] at hf ⊢
    rw [Nat.mul_comm q p,Nat.gcd_comm (Q q z),Nat.lcm_comm (a (q*z)),
      Nat.mul_comm (Q q (z-1)),Nat.mul_comm (side ..)]
    exact hf)
  rwa [slots_swap,Nat.mul_comm q p] at hh

def StepJump (z j m : Nat) :=
  (j=1 ∧ m=1) ∨ (j*(4*(a (z-1)+2))<m*a z ∧
    2*j^2*(z-2)*(a (z-1)+2)<m*a z*(z+2*j))

theorem StepBranch.jump (h : StepBranch z j m) (hz : 2≤z) :
    StepJump z j m := by
  rcases h with he|⟨v,hv,hh,ht⟩
  · exact .inl he
  right
  refine ⟨Nat.lt_of_le_of_lt (Nat.mul_le_mul_left _
    (Nat.mul_le_mul_right _ (by omega : 4≤2*v))) ht,?_⟩
  rw [show z-2+2*(j+1)=z+2*j by omega] at hh
  have hi := Nat.mul_lt_mul_of_pos_right ht (by omega : 0<z+2*j)
  rw [Nat.pow_two]
  refine Nat.lt_of_le_of_lt ?_ hi
  rw [show 2*(j*j)*(z-2)*(a (z-1)+2)=j*(2*(j*(z-2)))*(a (z-1)+2) by ac_rfl]
  exact Nat.le_trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _
    (Nat.mul_le_mul_left _ (Nat.le_of_lt hh)))) (Nat.le_of_eq (by ac_rfl))

theorem Peak.step_jump (h : Peak p q z) (hz : 26≤z)
    (hs : (test p q z).oneSided (a (z-1)+2))
    (hf : (test p q z).fits (a (z-1)+2)) :
    StepJump z (slots p q z) (multiplier (p*q*z)) :=
  (h.step_branch hz hs hf).jump (by omega)

end A211384Rounding
#print axioms A211384Rounding.slots_swap
#print axioms A211384Rounding.Peak.step_branch
#print axioms A211384Rounding.StepBranch.jump
#print axioms A211384Rounding.Peak.step_jump
