import A211384Track22LevelAlternative

/-!
# The reduced denominator forces a whole interval of low quotients
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}

theorem Peak.interval_bound (h : Peak p q z) (hb : 0<b)
    (hd : lossDiv p q z∣b) :
    b*a (p*(q*z))≤Q p z*((b-1)*a (q*z)) := by
  have ht := level_gap (by have := h.loss;omega) h.loss hd hb
  have hh := Nat.mul_le_mul_right (a (q*z)) ht
  rw [Nat.mul_comm (Q p (q*z)),Nat.mul_assoc,quot,Nat.mul_assoc (Q p z)] at hh
  exact hh

theorem Peak.interval_cost (h : Peak p q z) (hb : 0<b)
    (hd : lossDiv p q z∣b) (hm : 0<m) (hi : 0<i) (hl : i≤j)
    (he : q*z=m*j) (hu : Q p z≤Q p (m*i)) :
    b*(Q p z*a (m*i)+(j-i)*a (p*m))≤Q p z*((b-1)*a (q*z)) := by
  have hp := h.pair.left.large
  have hv := Nat.mul_le_mul_right (a (m*i)) hu
  rw [quot,←Nat.mul_assoc] at hv
  have ht := block_gain (Nat.mul_pos (by omega : 0<p) hm) hi hl
  rw [Nat.mul_assoc p m j,←he] at ht
  exact Nat.le_trans (Nat.mul_le_mul_left b (Nat.le_trans
    (Nat.add_le_add_right hv _) ht)) (h.interval_bound hb hd)

theorem Peak.interval_low (h : Peak p q z) (hb : 0<b)
    (hd : lossDiv p q z∣b) (hl : i<q*z)
    (hv : (b-1)*a (q*z)≤b*a i) : Q p i<Q p z := by
  have hp := h.pair.left.large
  have ht := Nat.mul_lt_mul_of_pos_left hl (by omega : 0<p)
  have := gap (Nat.le_of_lt ht)
  have he := Nat.mul_lt_mul_of_pos_left (by omega : a (p*i)<a (p*(q*z))) hb
  have hh := Nat.lt_of_lt_of_le he (Nat.le_trans (h.interval_bound hb hd)
    (Nat.mul_le_mul_left _ hv))
  rw [Nat.mul_left_comm (Q p z),←quot p i] at hh
  exact Nat.lt_of_mul_lt_mul_right (Nat.lt_of_mul_lt_mul_left hh)

end A211384Rounding
#print axioms A211384Rounding.Peak.interval_bound
#print axioms A211384Rounding.Peak.interval_cost
#print axioms A211384Rounding.Peak.interval_low
