import A211384Track22RecoverNarrowReturn

/-!
# Applying the rounded recovery estimates to both paths ending at six times the base
-/

namespace A211384Rounding.LastFall

variable {n p q z x y i j u v t b d c k l r s w : ℕ}

theorem FirstTilt.seven_force (h : FirstTilt n z (2*z) (7*q)) (hy : 3*z < 7*q)
    (hp : q.Prime) (hq : 4419 ≤ q)
    (hf : ∀ i, SevenLow z q i →
      bothBounds n 2 i (Q 2 i) (3*z-i) < Q 2 z ∨
      bothBounds n 3 i (Q 3 i) (2*z-i) < Q 3 z) :
    Earlier n := by
  obtain ⟨i,hi⟩ := h.seven_low hy hp hq
  have hn := h.floor
  have hs := (h.shrink_seven hy hp (by omega)).2.1
  have hu := hi.hi
  have hl := hi.lo
  by_contra he
  rcases hf i hi with hg|hg
  · have ht := (bothBounds_upper (by decide : 1 < 2) (by omega : 3 ≤ i)
      (le_refl (Q 2 i)) he (3*z-i)).1
    rw [Nat.add_sub_of_le (by omega)] at ht
    exact hg.not_ge ((h.seven_return hy).1.trans ht)
  have ht := (bothBounds_upper (by decide : 1 < 3) (by omega : 3 ≤ i)
    (le_refl (Q 3 i)) he (2*z-i)).1
  rw [Nat.add_sub_of_le (by omega)] at ht
  exact hg.not_ge ((h.ternary_pre h.base le_rfl (by omega)).trans ht)

end A211384Rounding.LastFall

#print axioms A211384Rounding.LastFall.FirstTilt.seven_force
