import A211384Track22RecoverFrontStep

/-!
# An upper limit on the total loss in terms of the successor modulus
-/

namespace A211384Rounding.LastFall

variable {n p q z x y i j u v t b d c k l r s w : ℕ}

theorem move_square (hp : 0 < p) (hz : 1 < z) (hu : Q p (z+1) ≤ b) (hd : b < Q p z) :
    (Q p z-b)*a z^2 < a (p*z)*modulus (z+1) := by
  have he := (move_cost hp hz hu hd).1
  have ht := step_le (show 3 ≤ z+1 by omega)
  rw [Nat.add_sub_cancel] at ht
  have hg := he.trans (Nat.mul_le_mul (show b ≤ Q p z by omega)
    (by omega : a (z+1)-a z ≤ modulus (z+1)))
  have hh := Nat.mul_lt_mul_of_pos_right ((Nat.lt_add_of_pos_right (positive hp)).trans_le hg)
    (positive (by omega : 0 < z))
  rw [Nat.mul_right_comm (Q p z),quot,Nat.mul_assoc (Q p z-b),←Nat.pow_two] at hh
  exact hh

theorem move_unit (hp : 0 < p) (hz : 1 < z) (hu : Q p (z+1) ≤ b) (hd : b < Q p z)
    (he : a (z+1) = a z+1) : (Q p z-b)*a z+a p ≤ b ∧ a z*a z < a (p*z) := by
  have hm := (move_cost hp hz hu hd).1
  rw [he,Nat.add_sub_cancel_left,Nat.mul_one] at hm
  have hh := Nat.le_mul_of_pos_left (a z) (by omega : 0 < Q p z-b)
  refine ⟨hm,?_⟩
  rw [← quot p z]
  exact Nat.mul_lt_mul_of_pos_right (by omega) (positive (by omega))

theorem FirstTilt.binary_price (h : FirstTilt n z (2*z) y) (hy : 3*(z+1) ≤ y) :
    dropAt z y*a z^2 < a (2*z)*modulus (z+1) ∧
      dropAt z y*a y*a z < modulus y*a (2*z) := by
  obtain ⟨hu,hd,_⟩ := h.binary_span hy
  exact ⟨move_square (by decide) h.base hu hd,(h.debit (by omega)).2⟩

end A211384Rounding.LastFall

#print axioms A211384Rounding.LastFall.move_square
#print axioms A211384Rounding.LastFall.move_unit
#print axioms A211384Rounding.LastFall.FirstTilt.binary_price
