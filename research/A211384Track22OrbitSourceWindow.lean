import A211384Track22OrbitSourceDepth

/-!
# Placing the growth interval below any sufficiently small deletion
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem orbit_source_window (hi : 0< i) (hd : 0<d) (hq : 24*i*d≤q)
    (hw : 12*i≤w) :
    ∃ k, 0<k ∧ ¬2∣k ∧ k≤2*q ∧ q*(w+1)≤2*(d*(2*i*(k*w))) ∧
      d*((2*i+i)*(k*w))≤q*(w+1) := by
  have h₀ := Nat.le_mul_of_pos_right (24*i) hd
  have h₁ := Nat.le_mul_of_pos_left w hi
  have h₂ := Nat.le_mul_of_pos_right q (show 0<w+1 by omega)
  obtain ⟨k,hk,ho,ha,hb⟩ := odd_above
    (Nat.mul_pos (Nat.mul_pos hd (by omega : 0<4*i)) (by omega : 0<w))
    (by omega : 0<q*(w+1))
  rw [Nat.mul_left_comm k,Nat.mul_assoc d,Nat.mul_assoc 4,Nat.mul_left_comm d 4] at ha hb
  rw [Nat.mul_assoc d,Nat.mul_assoc 4,Nat.mul_left_comm d 4] at hb
  have ht := Nat.mul_le_mul_right w hq
  rw [Nat.mul_comm (24*i),Nat.mul_assoc d,Nat.mul_assoc 24,Nat.mul_left_comm d 24] at ht
  rw [Nat.mul_succ] at ha hb
  have h₆ := Nat.mul_le_mul_left q (show 1≤w by omega)
  have h₇ := Nat.le_mul_of_pos_left (k*w) (Nat.mul_pos hd hi)
  rw [Nat.mul_assoc] at h₇
  refine ⟨k,hk,ho,?_,?_,?_⟩
  · apply Nat.le_of_mul_le_mul_right _ (by omega : 0<w)
    rw [Nat.mul_assoc 2]
    omega
  · rw [Nat.mul_assoc 2 i,Nat.mul_left_comm d 2,Nat.mul_succ q]
    omega
  rw [Nat.add_mul,Nat.mul_assoc 2 i,Nat.mul_add,Nat.mul_left_comm d 2,Nat.mul_succ q]
  omega

end A211384Rounding
#print axioms A211384Rounding.orbit_source_window
