import A211384Track22OriginCornerFraction
import A211384Track22OrbitStep

/-!
# An upper bound for the modulus at two arbitrary sides
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem Peak.orbit_mixed_price (h : Peak p q z)
    (hh : a (z-1)<2*(slots p q z+1)) :
    slots p q z*modulus (p*q*z)*a z<a (p*z)*a (q*z) ∧
    a (z-1)*modulus (p*q*z)*a z<3*a (p*z)*a (q*z) := by
  have hp := h.pair.left.large
  have hq := h.pair.right.large
  have hz := Nat.zero_lt_of_lt h.base
  have hv := Nat.mul_pos (Nat.zero_lt_of_lt hq) hz
  have hl := Nat.mul_lt_mul_of_pos_right (corner_num_slots hp hq hz).1
    (q_pos (Nat.zero_lt_of_lt hp) hz)
  rw [Nat.mul_assoc,corner_num_cross hp (by omega) hz,Nat.mul_left_comm] at hl
  have ht := Nat.mul_lt_mul_of_pos_right (Nat.lt_of_mul_lt_mul_left hl) (positive hv)
  rw [Nat.mul_assoc (slots ..),pitch hp hv,←Nat.mul_assoc p q] at ht
  have hm : modulus (p*q*z)<Q p z*a (q*z) := by
    refine Nat.lt_of_le_of_lt ?_ ((value_top (by omega) hz).mp h.loss)
    have hn := Nat.mul_pos (Nat.zero_lt_of_lt hp) hv
    rw [←Nat.mul_assoc] at hn
    rw [←multiplier_eq hn]
    exact Nat.le_mul_of_pos_left _ (mul_pos_of_step hn)
  have hx := Nat.mul_lt_mul_of_pos_right ht (positive hz)
  rw [Nat.mul_right_comm (Q p z),quot] at hx
  refine ⟨hx,?_⟩
  by_cases hj : slots p q z=0
  · rw [hj,Nat.zero_mul] at ht
    have hb := Nat.mul_lt_mul_of_pos_right hm (positive hz)
    rw [Nat.mul_right_comm (Q p z),quot] at hb
    rw [Nat.mul_assoc, Nat.mul_assoc 3]
    exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ (show a (z-1)≤3 by omega))
      (Nat.mul_lt_mul_of_pos_left hb (by decide))
  have hb := Nat.mul_lt_mul_of_pos_left hx (by decide : 0<3)
  rw [←Nat.mul_assoc 3,←Nat.mul_assoc 3,←Nat.mul_assoc 3 (a (p*z))] at hb
  exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
    (show a (z-1)≤3*slots p q z by omega))) hb

end A211384Rounding
#print axioms A211384Rounding.Peak.orbit_mixed_price
