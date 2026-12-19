import A211384Track22LevelInterval

/-!
# A necessary amount of growth on every admissible part of the row
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}

theorem Peak.row_excess (h : Peak p q z) (hb : 0<b)
    (hd : lossDiv p q z∣b) (hi : 0<i) (hl : i<q)
    (ho : p≠2 ∨ ¬2∣i) :
    b*(Q i z+(q-i))≤(b-1)*Q q z := by
  have hp := h.pair.left.large
  have hz := h.base
  have hs := h.before.scale h.pair.left hz hi ho
    (by
      rw [Nat.mul_assoc]
      exact Nat.mul_lt_mul_of_pos_left (Nat.mul_lt_mul_of_pos_right hl (by omega)) (by omega))
  rw [Nat.mul_comm i z] at hs
  have ht := h.interval_cost hb hd (by omega : 0<z) hi
    (Nat.le_of_lt hl) (Nat.mul_comm q z) hs
  apply Nat.le_of_mul_le_mul_right _ (positive (by omega : 0<z))
  apply Nat.le_of_mul_le_mul_left _ (q_pos (by omega : 0<p) (by omega : 0<z))
  rw [Nat.mul_assoc b,Nat.add_mul,quot]
  rw [Nat.mul_assoc (b-1),quot,Nat.mul_left_comm (Q p z) b,
    Nat.mul_add (Q p z),Nat.mul_left_comm (Q p z) (q-i),quot,
    Nat.mul_comm i z]
  exact ht

end A211384Rounding
#print axioms A211384Rounding.Peak.row_excess
