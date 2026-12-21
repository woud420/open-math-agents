import A211384Track22OrbitTrimFamily

/-!
# Locating a full run after four fifths of the side
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem orbit_final_window (hi : 0< i) (hq : 300*(i*i)≤q)
    (hw : 24*i≤w) :
    ∃ k, 0<k ∧ ¬2∣k ∧ k≤2*q ∧ 4*(q*(w+1))≤5*(5*i*(k*w)) ∧
      (5*i+i)*(k*w)≤q*(w+1) := by
  have h₀ := Nat.le_mul_of_pos_left i hi
  have h₁ := Nat.le_mul_of_pos_left w hi
  have h₂ := Nat.le_mul_of_pos_right q (show 0<w+1 by omega)
  obtain ⟨k,hk,ho,ha,hb⟩ := odd_above (Nat.mul_pos (show 0<25*i by omega)
    (by omega : 0<w)) (by omega : 0<4*(q*(w+1)))
  rw [Nat.mul_left_comm k,Nat.mul_assoc 25] at ha hb
  rw [Nat.mul_assoc 25] at hb
  have ht := Nat.mul_le_mul_right w (show 300*i≤q by omega)
  rw [Nat.mul_assoc 300] at ht
  rw [Nat.mul_succ q] at ha hb
  have h₆ := Nat.mul_le_mul_left q (show 1≤w by omega)
  have h₇ := Nat.le_mul_of_pos_left (k*w) hi
  refine ⟨k,hk,ho,?_,?_,?_⟩
  · apply Nat.le_of_mul_le_mul_right _ (by omega : 0<w)
    rw [Nat.mul_assoc 2]
    omega
  · rw [Nat.mul_assoc 5 i,Nat.mul_succ q]
    omega
  rw [Nat.add_mul,Nat.mul_assoc 5 i,Nat.mul_succ q]
  omega

end A211384Rounding
#print axioms A211384Rounding.orbit_final_window
