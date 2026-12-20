import A211384Track22FiniteJointLossTernCost

/-!
# Packing shifted ternary quotients below the predecessor
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem JointTern.lt (hr : JointTern x r) (hs : JointTern x s) (hh : r<s) :
    jointTern x s<jointTern x r := by
  apply Nat.lt_of_mul_lt_mul_left (a:=r)
  rw [hr.eq,←hs.eq]
  exact Nat.mul_lt_mul_of_pos_right hh (Nat.zero_lt_of_lt hs.pos)

theorem JointTern.move (hr : JointTern x r) (hs : JointTern x s) (hh : k*s≤m*r) :
    k*jointTern x r≤m*jointTern x s := by
  apply Nat.le_of_mul_le_mul_right _ (Nat.mul_pos hr.prime.pos hs.prime.pos)
  calc
    _ = (k*s)*(r*jointTern x r) := by ac_rfl
    _ ≤ (m*r)*(s*jointTern x s) := by rw [hr.eq,hs.eq]; exact Nat.mul_le_mul_right _ hh
    _ = _ := by ac_rfl

theorem JointTern.raise (hr : JointTern x r) (hs : JointTern x s)
    (hi : s<r) (hh : 6*m<s) :
    3*(m*jointTern x s)≤(r/2)*jointTern x r := by
  have hl : r≤2*(r/2)+1 := by omega
  rw [←Nat.mul_assoc]
  apply hs.move hr
  have h₁ := Nat.mul_le_mul_right r (by omega : 6*m+1≤s)
  have h₂ := Nat.mul_le_mul_right s hl
  rw [Nat.add_mul,Nat.one_mul,Nat.mul_assoc] at h₁ h₂
  rw [Nat.mul_comm s r] at h₁
  rw [Nat.mul_assoc]
  omega

theorem Prior.joint_tern_move (h : Prior n) (hn : 3*x≤n)
    (hr : JointTern x r) (hm : 0<m) (hh : 2*m<r) :
    jointTernQ x r*a (m*jointTern x r)≤a (3*x-1) := by
  have hu := Nat.mul_lt_mul_of_pos_right hh (Nat.zero_lt_of_lt hr.pos)
  rw [hr.eq,Nat.mul_assoc] at hu
  exact h.origin_join (by decide : 0<3) hr.pos hm (.inl (by decide)) (le_refl _) (by omega)
    (by omega)

theorem Prior.joint_tern_stack (h : Prior n) (hn : 3*x≤n)
    (hr : JointTern x r) (hs : JointTern x s) (hi : r<s) (hm : 0<m) (hh : 6*m<r) :
    jointTernQ x r*jointTernQ x s*a (m*jointTern x r)≤a (3*x-1) := by
  have h₁ := h.joint_tern_move hn hs (m:=s/2) (by omega)
    (by have := odd_prime_not_even (prime_iff.mpr hs.prime) (by omega);omega)
  have h₂ := hs.raise hr hi hh
  rw [Nat.mul_comm (jointTernQ ..),Nat.mul_assoc]
  exact le_trans (Nat.mul_le_mul_left _ (h.origin_join (by decide : 0<3) hr.pos hm
    (.inl (by decide)) (le_refl _) (le_refl _)
    (by have := Nat.mul_lt_mul_of_pos_right (by omega : 2*m<r) (Nat.zero_lt_of_lt hr.pos)
        rw [hr.eq,Nat.mul_assoc] at this
        omega))) (le_trans (Nat.mul_le_mul_left _ (term_mono h₂)) h₁)

end A211384Rounding
#print axioms A211384Rounding.JointTern.raise
#print axioms A211384Rounding.Prior.joint_tern_stack
