import A211384Track22OriginArea

/-!
# The additive term costs at most one unit of the preceding row
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem Peak.row_unit (h : Peak p q z) (hz : 27≤z)
    (hs : (test p q z).oneSided (a (z-1)+2))
    (hf : (test p q z).fits (a (z-1)+2)) :
    a (p*q)≤Q p (z-1)*Q q (z-1) := by
  have hp := h.pair.left.large
  have hq := h.pair.right.large
  have ho := h.pair.odd
  have hn := lt_index hp (Nat.mul_pos (by omega : 0<q) (by omega : 0<z))
  rw [←Nat.mul_assoc] at hn
  by_cases he : q=2
  · subst q
    have hv := lt_index (by decide : 1<2) (Nat.mul_pos (by omega : 0<p) (by omega : 0<z))
    rw [Nat.mul_left_comm 2 p,←Nat.mul_assoc] at hv
    rw [Nat.mul_comm p 2]
    exact Nat.le_trans (h.before.halving_binary h.pair.left (by omega)
      (by omega : 26≤z-1) (Nat.lt_of_le_of_lt (Nat.mul_le_mul_left _ (Nat.sub_le ..)) hv))
      (Nat.le_mul_of_pos_right _ (q_pos (by decide) (by omega)))
  have hh := h.before.halving_binary h.pair.right (by omega) (by omega : 26≤z-1)
    (Nat.lt_of_le_of_lt (Nat.mul_le_mul_left _ (Nat.sub_le ..)) hn)
  by_cases he' : p=2
  · subst p
    exact Nat.le_trans hh (Nat.le_mul_of_pos_left _ (q_pos (by decide) (by omega)))
  have hu := h.ridge_width (by omega) (.inl he') (by omega) hs hf
  have hl := Nat.mul_le_mul_right (Q p (z-1)) (by omega : z-1≤(z-2)*2)
  rw [Nat.mul_assoc] at hl
  have hv := Nat.lt_of_mul_lt_mul_left (Nat.lt_of_lt_of_le hu hl)
  have hi := Nat.le_trans (joint_double (by omega : 0<q)) hh
  exact Nat.le_trans (h.ridge_origin (.inl he')) (Nat.le_trans
    (Nat.mul_le_mul_right _ (Nat.le_of_lt hv)) (by
      rw [Nat.mul_comm 2,Nat.mul_assoc];exact Nat.mul_le_mul_left _ hi))

theorem Peak.row_area (h : Peak p q z) (hz : 27≤z)
    (hs : (test p q z).oneSided (a (z-1)+2))
    (hf : (test p q z).fits (a (z-1)+2)) :
    previousRow p q z ≤ Q p (z-1)*Q q (z-1)*(a (z-1)+1) := by
  rw [previousRow,Nat.mul_succ]
  exact Nat.add_le_add_left (h.row_unit hz hs hf) _

end A211384Rounding
#print axioms A211384Rounding.Peak.row_unit
#print axioms A211384Rounding.Peak.row_area
