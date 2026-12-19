import A211384Track22RidgeWidth

/-!
# A uniform finite lower bound for the jump at the base
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}

theorem Peak.ridge_ratio (h : Peak p q z) (hz : 3≤z)
    (hb : 0<b) (hs : (test p q z).oneSided b) (hf : (test p q z).fits b) :
    2*(z-2)*a (z-1)<(z-1)*a z := by
  have hp := h.pair.left.large
  have hu := (h.crossing hz).ridge_reset hb hs hf
  by_cases hl : p<z
  · have hh := ((h.crossing hz).ridge_triple hb hs hf (.inl hl)).1
    have hi := Nat.mul_lt_mul_of_pos_left hh (by omega : 0<z-1)
    rw [Nat.mul_left_comm,←Nat.mul_assoc] at hi
    exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ (by omega)) hi
  have ho := h.ridge_width hz (.inl (by omega)) hb hs hf
  have hi := Nat.mul_lt_mul_of_pos_right ho (positive (by omega : 0<z-1))
  rw [Nat.mul_assoc,Nat.mul_assoc (z-1),quot p (z-1)] at hi
  have hm := Nat.lt_of_le_of_lt
    (Nat.mul_le_mul_left 2 (term_mono (prev_index hp (by omega : 1<z)))) hu.2.2.1
  have hh := Nat.lt_trans (Nat.mul_lt_mul_of_pos_left hi (by decide : 0<2))
    (by rw [Nat.mul_left_comm];exact Nat.mul_lt_mul_of_pos_left hm (by omega))
  rw [←quot p z] at hh
  apply Nat.lt_of_mul_lt_mul_left (a:=Q p z)
  exact Nat.lt_of_le_of_lt (Nat.le_of_eq (by ac_rfl))
    (Nat.lt_of_lt_of_le hh (Nat.le_of_eq (by ac_rfl)))

theorem Peak.ridge_ratio_at (h : Peak p q z) (hz : 3≤z)
    (hb : 0<b) (hs : (test p q z).oneSided b) (hf : (test p q z).fits b)
    (hd : 0<d) (hi : i*(z-1)≤d*(2*(z-2))) :
    i*a (z-1)<d*a z := by
  have he := Nat.mul_lt_mul_of_pos_left (h.ridge_ratio hz hb hs hf) hd
  rw [←Nat.mul_assoc,←Nat.mul_assoc d (z-1)] at he
  have hh := Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ hi) he
  rw [Nat.mul_comm i,Nat.mul_comm d, Nat.mul_assoc,Nat.mul_assoc] at hh
  exact Nat.lt_of_mul_lt_mul_left hh

end A211384Rounding
#print axioms A211384Rounding.Peak.ridge_ratio
#print axioms A211384Rounding.Peak.ridge_ratio_at
