import A211384Track22FiniteOrbitTransfer
import A211384Track22FiniteSpanGridPower

/-!
# A lower bound independent of the prime support
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem Peak.orbit_exponent (h : Peak 2 q z) (hz : 6^81≤z)
    (hg : Q q z*a (z-1)<6*Q q (z-1)) (hq : 2^40≤q) :
    a (z-1)^11<a (2*z)^3 := by
  have h₀ := h.orbit_transfer (by omega) hg hq
  have h₁ := Nat.pow_le_pow_left
    (term_mono (by omega : (2*z+2)/3≤z-1)) 17
  have h₂ := le_trans h₀ (Nat.mul_le_mul_left _ h₁)
  have h₃ := Nat.le_of_mul_le_mul_right (by
    rw [←Nat.pow_add]
    exact h₂ : a (z-1)^37*a (z-1)^17≤6^27*a (2*z)^10*a (z-1)^17)
    (Nat.pow_pos (positive (by omega)))
  have h₄ := Nat.pow_le_pow_left h₃ 3
  rw [Nat.mul_pow,←Nat.pow_mul,←Nat.pow_mul,←Nat.pow_mul] at h₄
  have h₅ := step_base_size (by omega : 26≤z)
  have h₆ : 6^(27*3)<a (z-1) := by omega
  have h₇ := lt_of_le_of_lt h₄ (Nat.mul_lt_mul_of_pos_right h₆
    (Nat.pow_pos (positive (by omega))))
  by_contra! hu
  have h₈ := Nat.mul_le_mul_left (a (z-1)) (Nat.pow_le_pow_left hu 10)
  rw [←Nat.pow_mul,←Nat.pow_mul,←Nat.pow_succ'] at h₈
  exact not_le_of_gt h₇ h₈

theorem Peak.orbit_exponent_power (h : Peak 2 q z) (hz : 27≤z)
    (hs : (test 2 q z).oneSided (a (z-1)+2)) (hf : (test 2 q z).fits (a (z-1)+2))
    (hh : a (z-1)<2*(slots 2 q z+1))
    (hl : 6^81≤z) (hq : 2^40≤q) (hm : 0<m) (hp : spanGridFactor m*z≤q^m) :
    a (z-1)^11<a (2*z)^3 :=
  h.orbit_exponent hl (h.span_grid_other_power hz hs hf hh hm hp) hq

end A211384Rounding
#print axioms A211384Rounding.Peak.orbit_exponent
#print axioms A211384Rounding.Peak.orbit_exponent_power
