import A211384Track22OriginSplit
import A211384Track22InterpShiftOdd
import A211384Track22FiniteLanePoint
import A211384Track22FiniteInterp

/-!
# Large slot counts require four distinct primes
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

def HighSlot (z : Nat) :=
  2869≤z ∧ SmallFour z ∧
    (SpanOdd z ∨ ∃ x j, z=210*x ∧ 14≤x ∧ OddSupport 3 5 7 x ∧
      35*x<j ∧ j≤42*x ∧ 2869≤j ∧ SpanOdd j ∧
      a (21*x)*a (35*x)<j*modulus j)

theorem Prior.lane_high (h : Prior n) (hz : 30≤z) (hn : z-1<n)
    (hu : a (z-1)^2<4*modulus z) : HighSlot z := by
  rw [Nat.pow_two] at hu
  have hh := Nat.lt_of_lt_of_le hu (Nat.mul_le_mul_right _ (by omega : 4≤z))
  obtain ⟨hi,ho⟩ := h.small_four (by omega) (by omega) (by omega) hn hh
  refine ⟨hi,ho,?_⟩
  rcases h.span_alternative (by omega) (by omega) (by omega) hn hh with
    ha|⟨x,rfl,hx,hc,_⟩
  · exact .inl ha
  obtain ⟨j,h₁,h₂,h₃,h₄,h₅⟩ := h.lane_point hx hc (by omega) (by omega) hn hu
  exact .inr ⟨x,j,rfl,hx,hc,h₁,h₂,h₃,h₄,h₅⟩

theorem Peak.high_slot (h : Peak p q z) (hz : 26≤z)
    (hs : (test p q z).oneSided (a (z-1)+2))
    (hf : (test p q z).fits (a (z-1)+2))
    (hh : a (z-1)<2*(slots p q z+1)) : HighSlot z := by
  have ha := (h.origin_high hz hs hf hh).1
  have hi : 30≤z := by
    by_contra! hc
    have hu := Nat.lt_of_le_of_lt (Nat.pow_le_pow_left
      (term_mono (by omega : 25≤z-1)) 2) (Nat.lt_of_lt_of_le ha
        (Nat.mul_le_mul_left _ (term_mono (by omega : z≤29))))
    rw [shift_odd_data.1] at hu
    have hl := Nat.pow_le_pow_left (term_mono (by decide : 18≤25)) 2
    rw [show a 18=120 by decide] at hl
    exact Nat.not_lt_of_ge (Nat.le_trans (by decide) hl) hu
  rw [(h.step_resets (by omega) (by omega) hs hf).1] at ha
  have hp := h.pair.left.large
  have hq := h.pair.right.large
  have hn := Nat.le_mul_of_pos_left z (Nat.mul_pos (by omega : 0<p) (by omega : 0<q))
  exact h.before.lane_high hi (by omega) ha

end A211384Rounding
#print axioms A211384Rounding.Prior.lane_high
#print axioms A211384Rounding.Peak.high_slot
