import A211384Track22RecoverGridSmall

/-!
# One budget for the complete last drop, without slack in the denominator
-/

namespace A211384Rounding.LastFall

variable {n p q z x y i j u v t b d c k l r s w : ℕ}

open PowerLoss

theorem old_cost (ht : 1 < p) (hi : 3 ≤ i) (hl : Q p i < Q p (i-1)) :
    (Q p (i-1)-Q p i) * a (i-1) + a p ≤ Q p i * (a i-a (i-1)) := by
  have hh := cost (by omega : 0 < p) hi (le_refl (Q p (i-1))) (le_refl (Q p i))
  have := Nat.mul_le_mul_right (a (i-1)) hl.le
  rw [Nat.sub_mul,Nat.mul_sub]
  omega

theorem FirstTilt.full_charge (h : FirstTilt n z (2*z) y)
    (hy : 3*z < y) (hq : q ≤ z) (hm : modulus y ≤ b*a q) :
    Q 2 (y-1) - Q 2 y < b ∧
      (Q 2 (y-1) - Q 2 y)*a z < a y - a (y-1) := by
  obtain ⟨_,hd,hj,_⟩ := h.binary hy
  have hz := h.base
  have hu := (Nat.lt_add_of_pos_right (positive (by decide : 0 < 2))).trans_le
    (old_cost (by decide : 1 < 2) (by omega) (hd.trans_le hj))
  have hh := (Nat.mul_le_mul_left (Q 2 (y-1)-Q 2 y)
    (term_mono (by omega : 2*z ≤ y-1))).trans_lt hu
  rw [←quot 2 z,Nat.mul_left_comm] at hh
  have he := (Nat.mul_le_mul_right _ hd.le).trans_lt hh
  have hs := Nat.lt_of_mul_lt_mul_left he
  have ht := step_le (by omega : 3 ≤ y)
  have hv := (Nat.mul_le_mul_left _ (term_mono hq)).trans_lt hs
  exact ⟨Nat.lt_of_mul_lt_mul_right (hv.trans_le (by omega : a y-a (y-1) ≤ b*a q)),hs⟩

end A211384Rounding.LastFall

#print axioms A211384Rounding.LastFall.old_cost
#print axioms A211384Rounding.LastFall.FirstTilt.full_charge
