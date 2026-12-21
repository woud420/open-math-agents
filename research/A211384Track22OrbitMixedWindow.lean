import A211384Track22OrbitMixedPrice

/-!
# Placing a run entirely between one half and five sixths of the side
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem orbit_mixed_window (hi : 0< i) (hq : 72*(i*i)≤q)
    (hw : 12*i≤w) :
    ∃ k, 0<k ∧ ¬2∣k ∧ k≤2*q ∧ q*(w+1)≤2*(2*i*(k*w)) ∧
      6*(3*i*(k*w))≤5*(q*(w+1)) := by
  have h₀ := Nat.le_mul_of_pos_left i hi
  have h₁ := Nat.le_mul_of_pos_left w hi
  have h₂ := Nat.le_mul_of_pos_right q (show 0<w+1 by omega)
  obtain ⟨k,hk,ho,ha,hb⟩ := odd_above (Nat.mul_pos (show 0<4*i by omega)
    (by omega : 0<w)) (by omega : 0<q*(w+1))
  rw [Nat.mul_left_comm k,Nat.mul_assoc 4] at ha hb
  rw [Nat.mul_assoc 4] at hb
  have ht := Nat.mul_le_mul_right w (show 72*i≤q by omega)
  rw [Nat.mul_assoc 72] at ht
  rw [Nat.mul_succ] at ha hb
  have h₆ := Nat.mul_le_mul_left q (show 1≤w by omega)
  have h₇ := Nat.le_mul_of_pos_left (k*w) hi
  refine ⟨k,hk,ho,?_,?_,?_⟩
  · apply Nat.le_of_mul_le_mul_right _ (by omega : 0<w)
    rw [Nat.mul_assoc 2]
    omega
  · rw [Nat.mul_assoc 2 i,Nat.mul_succ q]
    omega
  rw [Nat.mul_assoc 3,Nat.mul_succ q]
  omega

end A211384Rounding
#print axioms A211384Rounding.orbit_mixed_window
