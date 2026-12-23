import A211384Track22RecoverRimFlat

/-!
# Equality at six times the base from one short overshoot
-/

namespace A211384Rounding.LastFall

variable {n p q z x y i j u v t b d c k l r s w : ℕ}

theorem FirstTilt.binary_corner (h : FirstTilt n z x y)
    (hy : 3*z < y)
    (hs : a y-a (3*z) ≤ a z) (he : Q 2 y = Q 2 z) :
    Q 2 (3*z) = Q 2 z := by
  have hz := h.base
  have hn := h.floor
  have hl := h.binary_pre hz le_rfl (by omega : 2*(3*z) < n)
  have hd := PowerLoss.strict_index (Nat.mul_lt_mul_of_pos_left hy (by decide : 0 < 2))
  rw [←quot 2 (3*z),←quot 2 y,he] at hd
  have ht : a y ≤ a (3*z) + a z := by omega
  have hh := hd.trans_le (Nat.mul_le_mul_left _ ht)
  rw [Nat.mul_add,quot 2 z] at hh
  have hm := term_mono (show 2*z ≤ 3*z by omega)
  by_contra he'
  have hv := Nat.mul_le_mul_right (a (3*z)) (show Q 2 z+1 ≤ Q 2 (3*z) by omega)
  rw [Nat.add_mul,Nat.one_mul] at hv
  omega

theorem FirstTilt.corner (h : FirstTilt n z x y) (hx : 2*z < x) (hy : 3*z < y)
    (hu : a x-a (2*z) ≤ a z) (hv : a y-a (3*z) ≤ a z) :
    Q 2 (3*z) = Q 2 z ∧ Q 3 (2*z) = Q 3 z ∧
    a (6*z) = Q 2 z*Q 3 z*a z := by
  have hz := h.base
  have hd := h.binary_corner hy hv (h.flat_two hx hu)
  have hh := ratio_swap (p:=2) (r:=3) (by omega : 0 < z)
  rw [hd,Nat.mul_comm (Q 2 z)] at hh
  refine ⟨hd,(Nat.eq_of_mul_eq_mul_right (q_pos (by decide) (by omega)) hh).symm,?_⟩
  rw [Nat.mul_assoc,quot,← hd,quot,←Nat.mul_assoc]

end A211384Rounding.LastFall

#print axioms A211384Rounding.LastFall.FirstTilt.binary_corner
#print axioms A211384Rounding.LastFall.FirstTilt.corner
