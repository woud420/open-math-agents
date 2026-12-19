import A211384Track22DyadicGap

/-!
# Placing two tripling intervals near a larger low quotient
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}

theorem tri_left (hx : 10000≤x) (ht : 21*x≤10*t) :
    ∃ m z, 0<m ∧ 67*x≤100*z ∧ 100*z≤99*x ∧
      65*t≤100*(m*z) ∧ 3*(m*z)≤2*t := by
  obtain ⟨m,hm,h₁,h₂⟩ := ceil_mul (by omega : 0<100*x) (by omega : 0<66*t)
  rw [Nat.mul_left_comm m 100] at h₁ h₂
  have hl : 100*(m*x)≤99*t := by
    by_cases he : m≤2
    · have := Nat.mul_le_mul_right x he
      omega
    have := Nat.mul_le_mul_right x (show 3≤m by omega)
    omega
  obtain ⟨z,_,hz,hw⟩ := ceil_mul (by omega : 0<100*m)
    (by omega : 0<max (67*(m*x)) (65*t))
  rw [Nat.mul_comm z,Nat.mul_assoc] at hz hw
  have hi := Nat.mul_le_mul_left m hx
  rw [Nat.mul_comm m 10000] at hi
  refine ⟨m,z,hm,?_,?_,by omega,by omega⟩
  · apply Nat.le_of_mul_le_mul_left _ hm
    rw [Nat.mul_left_comm m 67,Nat.mul_left_comm m 100]
    omega
  apply Nat.le_of_mul_le_mul_left _ hm
  rw [Nat.mul_left_comm m 99,Nat.mul_left_comm m 100]
  omega

theorem tri_right (hx : 10000≤x) (ht : 21*x≤10*t) :
    ∃ m z, 0<m ∧ 67*x≤100*z ∧ 100*z≤99*x ∧
      t≤m*z ∧ 100*(m*z)≤101*t := by
  obtain ⟨m,hm,h₁,h₂⟩ := ceil_mul (by omega : 0<100*x) (by omega : 0<102*t)
  rw [Nat.mul_left_comm m 100] at h₁ h₂
  obtain ⟨z,_,hz,hw⟩ := ceil_mul (by omega : 0<100*m)
    (by omega : 0<max (67*(m*x)) (100*t))
  rw [Nat.mul_comm z,Nat.mul_assoc] at hz hw
  have hi := Nat.mul_le_mul_left m hx
  rw [Nat.mul_comm m 10000] at hi
  refine ⟨m,z,hm,?_,?_,by omega,by omega⟩
  · apply Nat.le_of_mul_le_mul_left _ hm
    rw [Nat.mul_left_comm m 67,Nat.mul_left_comm m 100]
    omega
  apply Nat.le_of_mul_le_mul_left _ hm
  rw [Nat.mul_left_comm m 99,Nat.mul_left_comm m 100]
  omega

end A211384Rounding
#print axioms A211384Rounding.tri_left
#print axioms A211384Rounding.tri_right
