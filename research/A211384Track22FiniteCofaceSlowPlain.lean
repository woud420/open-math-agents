import A211384Track22FiniteCofaceSlowBits
import A211384Track22InterpShiftOdd

/-!
# Bounding the two sides for every passing one-sided test
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

def slowCeiling (z : Nat) := 64*tieBits (3*(z-1))^2

theorem Peak.slow_both_sides (h : Peak p q z) (hz : 27≤z)
    (hs : (test p q z).oneSided (a (z-1)+2)) (hf : (test p q z).fits (a (z-1)+2)) :
    p<8*tieBits (3*(z-1)) ∨ q<slowCeiling z := by
  have hl : 3*(z-1)≥29 := by omega
  have hi : 8≤tieBits (3*(z-1)) := by
    have hx := term_mono hl
    rw [shift_odd_data.1] at hx
    unfold tieBits
    have := (Nat.le_log2 (by omega : a (3*(z-1))≠0)).mpr
      (by omega : 2^7≤a (3*(z-1)))
    omega
  by_contra! hh
  obtain ⟨hp,hq⟩ := hh
  unfold slowCeiling at hq
  have ht := Nat.pow_le_pow_left hi 2
  have hv := h.slow_no_slots hz hs hf (by omega) (by omega)
    (by omega : 0<2*tieBits (3*(z-1))) (by omega) (by
      rw [Nat.mul_pow,←Nat.mul_assoc];exact hq)
  exact Nat.lt_irrefl _ hv

theorem Peak.slow_plain_descent (h : Peak p q z) (hz : 27≤z) (hc : ¬Nat.Prime z)
    (hs : (test p q z).oneSided (a (z-1)+2))
    (hp : 8*tieBits (3*(z-1))≤p) (hq : slowCeiling z≤q) :
    FailedComposite p q z ∧ Earlier (p*q*z) := by
  apply h.test_descent (by omega) hc
  intro hf
  rcases h.slow_both_sides hz hs hf with ha|ha <;>omega

end A211384Rounding
#print axioms A211384Rounding.Peak.slow_both_sides
#print axioms A211384Rounding.Peak.slow_plain_descent
