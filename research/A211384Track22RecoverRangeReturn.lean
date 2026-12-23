import A211384Track22RecoverRangeTie

/-!
# All intervals between the two ranges must repay the full strict difference
-/

namespace A211384Rounding.LastFall

variable {n p q z x y i j u v t b d c k l r s w : ℕ}

theorem FirstTie.all_returns (h : FirstTie n z (2*z) y)
    (hb : z < b) (hy : 3*b ≤ y) (ht : 3*z ≤ t) (hl : t < y)
    (he : ¬ Earlier n) :
    b < t ∧
    Q 2 z < bothBounds n 2 b (Q 2 b) (t-b) ∧
    Q 2 z-Q 2 y+2 + accumulated (fallSize 2) b (t-b) ≤
      accumulated (riseCap n 2) b (t-b) := by
  have hz := h.after_two
  have hx := h.box
  obtain ⟨h₀,h₁,h₂⟩ := h.binary_band hb hy ht hl
  obtain ⟨ha,hh⟩ := bothBounds_upper (by decide : 1 < 2) (by omega : 3 ≤ b)
    (le_refl (Q 2 b)) he (t-b)
  rw [Nat.add_sub_of_le (show b ≤ t by omega)] at ha
  exact ⟨by omega,by omega,by omega⟩

theorem FirstTie.range_gain (h : FirstTie n z (2*z) y)
    (hb : z < b) (hy : 3*b ≤ y) (ht : 3*z ≤ t) (hl : t < y) :
    (Q 2 z-Q 2 y+2)*a t + Q 2 b*(a t-a b) ≤ a (2*t)-a (2*b) := by
  have ht' := h.box
  obtain ⟨h₀,h₁,h₂⟩ := h.binary_band hb hy ht hl
  have hh := Nat.mul_le_mul_right (a t)
    (show Q 2 z-Q 2 y+2+Q 2 b ≤ Q 2 t by omega)
  rw [Nat.add_mul _ (Q 2 b),quot] at hh
  have hi := Nat.mul_le_mul_left (Q 2 b) (term_mono (show b ≤ t by omega))
  rw [quot 2 b] at hi
  rw [Nat.mul_sub,quot 2 b]
  omega

end A211384Rounding.LastFall

#print axioms A211384Rounding.LastFall.FirstTie.all_returns
#print axioms A211384Rounding.LastFall.FirstTie.range_gain
