import A211384Track22OriginCornerFraction
import A211384Track22DebtSquare

/-!
# Cost of every earlier numerator after the greedy multiplication
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem corner_num_greedy (hp : 1<p) (hq : 0<q) (hz : 0<z) :
    Q p (q*z)=multiplier (p*q*z)*K p (q*z) := by
  apply Nat.eq_of_mul_eq_mul_right (positive (Nat.mul_pos hq hz))
  rw [quot,Nat.mul_assoc (multiplier _),pitch hp (Nat.mul_pos hq hz),
    ←Nat.mul_assoc p q,multiplier_eq (Nat.mul_pos (Nat.mul_pos (by omega) hq) hz)]

theorem corner_num_drop (hp : 1<p) (hq : 0<q) (hz : 0<z) :
    Q p (q*z)<Q p z ↔ multiplier (p*q*z)*cornerNum p q z<requirement p q z := by
  have hv := requirement_pos (Nat.zero_lt_of_lt hp) hq hz
  conv => rhs; rw [←Nat.mul_lt_mul_right (q_pos (Nat.zero_lt_of_lt hp) hz)]
  rw [←Nat.mul_lt_mul_left hv,Nat.mul_assoc (multiplier _),
    corner_num_cross hp hq hz,Nat.mul_left_comm (multiplier _),←corner_num_greedy hp hq hz]

theorem Peak.corner_num_lower (h : Peak p q z) :
    multiplier (p*q*z)*cornerNum p q z<requirement p q z :=
  (corner_num_drop h.pair.left.large (Nat.zero_lt_of_lt h.pair.right.large)
    (Nat.zero_lt_of_lt h.base)).mp h.loss

theorem Peak.cut_price (h : Peak p q z) (hw : 0<w ∧ w<z ∧ w∣z) :
    multiplier (p*q*z)*cutNum p q z w<requirement p q z := by
  have hp := Nat.zero_lt_of_lt h.pair.left.large
  have hq := Nat.zero_lt_of_lt h.pair.right.large
  have hz := Nat.zero_lt_of_lt h.base
  exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_left _
    (Nat.le_of_dvd (corner_num_pos hz) (cut_num_dvd hp hq hz hw))) h.corner_num_lower

end A211384Rounding
#print axioms A211384Rounding.corner_num_drop
#print axioms A211384Rounding.Peak.corner_num_lower
#print axioms A211384Rounding.Peak.cut_price
