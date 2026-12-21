import A211384Track22FiniteJointLossMildGapNext

/-!
# Discrete spacing of two projected rows
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem joint_mild_gap_fifth (hq : 17≤q) (ho : ¬2∣q) :
    ∃ m,0<m ∧ ¬2∣m ∧ 2*m<q ∧ 17*m≥7*q := by
  exact ⟨(q+1)/4*2-1,by omega,by omega,by omega,by omega⟩

theorem joint_mild_gap_left (hp : 5≤p) :
    ∃ k,0<k ∧ p≤4*k ∧ 5*k≤2*p := by
  exact ⟨2*p/5,by omega,by omega,by omega⟩

theorem joint_mild_gap_right (hr : 11≤r) :
    ∃ b,0<b ∧ ¬2∣b ∧ r≤4*b ∧ 5*b≤2*r := by
  exact ⟨(2*r+5)/10*2-1,by omega,by omega,by omega,by omega⟩

theorem joint_mild_gap_pad (hq : 17*m≥7*q) (hk : 5*k≤2*p)
    (he : z=p*x) (hj : 35*(w+1)≤z) (hw : w≤m*w) :
    k*(q*x)+w≤m*(z-1) := by
  have h₁ := Nat.mul_le_mul (Nat.mul_le_mul_left 7 hk) (le_refl (q*x))
  have h₂ := Nat.mul_le_mul_right (2*(p*x)) hq
  have h₃ := Nat.mul_le_mul_left m hj
  rw [Nat.mul_left_comm m 35,Nat.mul_add,Nat.mul_one] at h₃
  rw [Nat.mul_sub,Nat.mul_one]
  have h₄ : 35*(k*(q*x))≤34*(m*z) := by
    rw [he]
    exact le_trans (le_of_eq (by ring)) (le_trans h₁ (le_trans
      (le_of_eq (by ring)) (le_trans h₂ (le_of_eq (by ring)))))
  omega

end A211384Rounding
#print axioms A211384Rounding.joint_mild_gap_pad
