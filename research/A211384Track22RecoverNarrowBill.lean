import A211384Track22RecoverNarrow

/-!
# Charging both short intervals to the full final quotient decrease
-/

namespace A211384Rounding.LastFall

variable {n p q z x y i j u v t b d c k l r s w : ℕ}

theorem FirstTilt.narrow_bill (h : FirstTilt n z (2*z) y) (hy : 3*z < y)
    (hm : modulus y ≤ b*a q) (hd : d = Q 2 (y-1) - Q 2 y) :
    0 < d ∧ d * a z * a y < b * a q * a (2*z) + d * b * a q * a z := by
  obtain ⟨_,hl,hu,_,hv⟩ := h.binary hy
  have hz := h.base
  have he := (Nat.lt_add_of_pos_right (positive (by decide : 0 < 2))).trans_le
    (immediate_cost (by decide : 0 < 2) (by omega : 3 ≤ y) le_rfl (hl.trans_le hu))
  have hh := he.trans_le (Nat.mul_le_mul_left _ hm)
  rw [←hd] at hh
  refine ⟨by omega,?_⟩
  have ht := Nat.mul_lt_mul_of_pos_right hh (positive (by omega : 0 < z))
  have hg := Nat.mul_le_mul_right (b*a q*a z) (show Q 2 (y-1) ≤ Q 2 z+d by omega)
  rw [Nat.add_mul,Nat.mul_left_comm (Q 2 z),quot] at hg
  rw [Nat.mul_assoc (Q 2 (y-1))] at ht
  rw [Nat.mul_right_comm d]
  exact (ht.trans_le hg).trans_eq (by ac_rfl)

end A211384Rounding.LastFall

#print axioms A211384Rounding.LastFall.FirstTilt.narrow_bill
