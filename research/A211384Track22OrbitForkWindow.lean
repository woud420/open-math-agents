import A211384Track22OrbitCodeSplit

/-!
# Moving the final growth interval to any eligible divisor
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem orbit_fork_window (hi : 0< i) (hd : 0<d) (hq : 300*i*d≤q)
    (hw : 24*i≤w) :
    ∃ k, 0<k ∧ ¬2∣k ∧ k≤2*q ∧
      4*(q*(w+1))≤5*(d*(5*i*(k*w))) ∧ d*((5*i+i)*(k*w))≤q*(w+1) := by
  have h₀ := Nat.le_mul_of_pos_right (300*i) hd
  have h₁ := Nat.le_mul_of_pos_left w hi
  have h₂ := Nat.le_mul_of_pos_right q (show 0<w+1 by omega)
  obtain ⟨k,hk,ho,ha,hb⟩ := odd_above
    (Nat.mul_pos (Nat.mul_pos hd (by omega : 0<25*i)) (by omega : 0<w))
    (show 0<4*(q*(w+1)) by omega)
  rw [Nat.mul_left_comm k,Nat.mul_assoc d,Nat.mul_assoc 25,Nat.mul_left_comm d 25] at ha hb
  rw [Nat.mul_assoc d,Nat.mul_assoc 25,Nat.mul_left_comm d 25] at hb
  have ht := Nat.mul_le_mul_right w hq
  rw [Nat.mul_comm (300*i),Nat.mul_assoc d,Nat.mul_assoc 300,Nat.mul_left_comm d 300] at ht
  rw [Nat.mul_succ] at ha hb
  have h₆ := Nat.mul_le_mul_left q (show 1≤w by omega)
  have h₇ := Nat.le_mul_of_pos_left (k*w) (Nat.mul_pos hd hi)
  rw [Nat.mul_assoc] at h₇
  refine ⟨k,hk,ho,?_,?_,?_⟩
  · apply Nat.le_of_mul_le_mul_right _ (by omega : 0<w)
    rw [Nat.mul_assoc 2]
    omega
  · rw [Nat.mul_assoc 5 i,Nat.mul_left_comm d 5,Nat.mul_succ q]
    omega
  rw [Nat.add_mul,Nat.mul_assoc 5 i,Nat.mul_add,Nat.mul_left_comm d 5,Nat.mul_succ q]
  omega

end A211384Rounding
#print axioms A211384Rounding.orbit_fork_window
