import A211384Track22RecoverOddChoice

/-!
# A shorter interval must supply a large increment
-/

namespace A211384Rounding.LastFall

variable {n p q z x y i j u v t b d c k l r s w : ℕ}

theorem short_pigeon (hw : 0 < w) (hc : 2*b ≤ a y)
    (hh : y ≤ z) (hl : 2*(z-y) ≤ w) (hi : a y^2 < b*a z) :
    ∃ j, y < j ∧ j ≤ z ∧ a y^2 < w*b*(a j-a (j-1)) := by
  by_contra! he
  have ht : ∀ t : ℕ, y+t ≤ z → w*b*a (y+t) ≤ w*b*a y + t*a y^2 := by
    intro t
    induction t with
    | zero => simp
    | succ t ih =>
      intro hs
      have hh' := ih (by omega)
      have hg := he (y+t+1) (by omega) (by omega)
      rw [Nat.add_sub_cancel,Nat.mul_sub] at hg
      rw [←Nat.add_assoc,Nat.succ_mul t]
      omega
  have hg := ht (z-y) (by omega)
  rw [Nat.add_sub_of_le hh,Nat.mul_assoc w b,Nat.mul_assoc w b] at hg
  have hm := Nat.mul_le_mul_left w (Nat.mul_le_mul_right (a y) hc)
  rw [Nat.mul_assoc, Nat.mul_left_comm,←Nat.pow_two] at hm
  have hd := Nat.mul_le_mul_right (a y^2) hl
  rw [Nat.mul_assoc] at hd
  have := Nat.mul_lt_mul_of_pos_left hi hw
  omega

theorem close_power (h : Prior n) (hn : z < n) (hw : (2^128)^4 ≤ w)
    (ht : w ≤ 21*(z*z*z*z)) : 8*w^4 ≤ a z := by
  have hg : 2^125 ≤ z := by
    by_contra! he
    have hh := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul he.le he.le) he.le) he.le
    omega
  have he := lower_nineteen h (by omega : 0 < z) hn
  have hh : 11786^19*(8*21^4) ≤ z^3 :=
    (by decide +kernel : 11786^19*(8*21^4) ≤ (2^125)^3).trans (Nat.pow_le_pow_left hg _)
  apply Nat.le_of_mul_le_mul_left _ (show 0 < 11786^19 by decide +kernel)
  apply (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ht 4))).trans
  rw [Nat.mul_pow,←Nat.mul_assoc 8,←Nat.mul_assoc,show z*z*z*z=z^4 by ring,
    ←Nat.pow_mul]
  exact (Nat.mul_le_mul_right _ hh).trans (by rw [←Nat.pow_add];exact he)

end A211384Rounding.LastFall

#print axioms A211384Rounding.LastFall.short_pigeon
#print axioms A211384Rounding.LastFall.close_power
