import A211384Track22ActualShiftFixed

/-!
# Removing the unspecified threshold for rows two and three
-/

namespace A211384Rounding.LastFall

variable {n p q z x y i j u v t b d c k l r s w : ℕ}

theorem explicit_endpoint_two (h : Peak 2 q z) (hz : z.Prime) (hl : 313 ≤ z)
    (hq : 5 ≤ q) : Q 2 (q*z-1) ≤ Q 2 (q*z) := by
  have hh := lt_index (by decide : 1 < 2) (Nat.mul_pos (by omega : 0 < q) hz.pos)
  rw [← Nat.mul_assoc] at hh
  have hi := shift_grid_two h.before (show 625 ≤ 2*z by omega) hq
    (i:=2*(q*z)) (by omega : 5*(2*(q*z)) ≤ 12*(q*z)) (Nat.mul_left_comm ..) hh
  have hm := Nat.mul_le_mul_left (Q 2 z) (semi_mod h.pair.right (prime_iff.mpr hz))
  rw [Nat.mul_left_comm,quot] at hm
  have := lt_index h.pair.right.large hz.pos
  exact no_terminal_fall (by decide) (by omega) (hm.trans hi.le) h.loss

theorem explicit_endpoint_three (h : Peak 3 q z) (hz : z.Prime) (hl : 175 ≤ z)
    (hq : 7 ≤ q) : Q 3 (q*z-1) ≤ Q 3 (q*z) := by
  have hh := lt_index (by decide : 1 < 3) (Nat.mul_pos (by omega : 0 < q) hz.pos)
  rw [← Nat.mul_assoc] at hh
  have hi := shift_grid_three h.before (show 525 ≤ 3*z by omega) hq
    (i:=3*(q*z)) (by omega : 3*(3*(q*z)) ≤ 10*(q*z)) (Nat.mul_left_comm ..) hh
  have hm := Nat.mul_le_mul_left (Q 3 z) (semi_mod h.pair.right (prime_iff.mpr hz))
  rw [Nat.mul_left_comm,quot] at hm
  have := lt_index h.pair.right.large hz.pos
  exact no_terminal_fall (by decide) (by omega) (hm.trans hi.le) h.loss

theorem explicit_endpoint_factor (h : Peak p q z) (hz : z.Prime) (hl : 313 ≤ z)
    (ho : (p=2 ∧ 5 ≤ q) ∨ (p=3 ∧ 7 ≤ q))
    (ht : 1 < t) (hu : 0 < u) (hh : p≠2 ∨ ¬2 ∣ u) (he : u*t=q*z-1) :
    Q p t ≤ Q p (q*z) ∧ Q p t < Q p z := by
  have hp := h.pair.left.large
  have hi := lt_index h.pair.right.large hz.pos
  have hv := h.before.scale h.pair.left ht hu hh (by
    rw [he,Nat.mul_assoc]
    exact Nat.mul_lt_mul_of_pos_left (by omega) (by omega))
  rw [he] at hv
  have hs : Q p (q*z-1) ≤ Q p (q*z) := by
    rcases ho with ⟨rfl,hq⟩|⟨rfl,hq⟩
    · exact explicit_endpoint_two h hz hl hq
    exact explicit_endpoint_three h hz (by omega) hq
  exact ⟨hv.trans hs,(hv.trans hs).trans_lt h.loss⟩

end A211384Rounding.LastFall

#print axioms A211384Rounding.LastFall.explicit_endpoint_two
#print axioms A211384Rounding.LastFall.explicit_endpoint_three
#print axioms A211384Rounding.LastFall.explicit_endpoint_factor
