import A211384Track22RecoverRangePrice

/-!
# A return must fit both rounded endpoints and every intermediate modulus
-/

namespace A211384Rounding.LastFall

variable {n p q z x y i j u v t b d c k l r s w : ℕ}

theorem FirstTie.round_interval (h : FirstTie n z (2*z) y)
    (hb : z < b) (hy : 3*b ≤ y) (ht : 3*z ≤ t) (hl : t < y)
    (he : ¬ Earlier n) :
    aboveGate 2 t (Q 2 z) ≤ bothBounds n 2 b (gate 2 b (Q 2 y-1)) (t-b) ∧
    aboveGate 2 t (Q 2 z) + accumulated (fallSize 2) b (t-b) ≤
      gate 2 b (Q 2 y-1) + accumulated (riseCap n 2) b (t-b) := by
  have hz := h.after_two
  have hx := h.box
  obtain ⟨hh,_,hu,_⟩ := h.range_round hb hy ht hl
  obtain ⟨ha,hv⟩ := bothBounds_upper (by decide : 1 < 2) (by omega : 3 ≤ b)
    hh he (t-b)
  rw [Nat.add_sub_of_le (show b ≤ t by omega)] at ha
  exact ⟨hu.trans ha,by omega⟩

theorem FirstTie.round_debit (h : FirstTie n z (2*z) y)
    (hb : z < b) (hy : 3*b ≤ y) (ht : 3*z ≤ t) (hl : t < y) :
    (aboveGate 2 t (Q 2 z)-Q 2 y)*a t <
      Q 2 y*accumulated modulus t (y-t) := by
  have hz := h.after_two
  have hh := (h.range_round hb hy ht hl).2.2.2
  have ha := prefix_greedy (by omega : 2 ≤ t) (y-t)
  rw [Nat.add_sub_of_le hl.le] at ha
  have hv := Nat.mul_le_mul_left (Q 2 y) ha
  have hi := term_mono hl.le
  have hr := Nat.mul_le_mul_left (Q 2 y) hi
  rw [Nat.mul_add] at hv
  rw [Nat.sub_mul]
  have ht' := q_pos (by decide : 0 < 2) (by omega : 0 < y)
  have hj := Nat.mul_lt_mul_of_pos_left (PowerLoss.strict_index hl) ht'
  omega

end A211384Rounding.LastFall

#print axioms A211384Rounding.LastFall.FirstTie.round_interval
#print axioms A211384Rounding.LastFall.FirstTie.round_debit
