import A211384Track21TripleWideFive

/-!
# A uniform bound at scale five
-/
namespace A211384Track20
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy
open A211384Global A211384Edge A211384Prong A211384GreedyTable.Fifth
open A211384GrowthTriple A211384Short A211384EvenTriple A211384Jump17 Finset
open A211384Dual18 A211384Edge18
set_option maxHeartbeats 25000000
set_option maxRecDepth 48000
variable {N n p q r d u v z m x y t k C H i B : ℕ}

open A211384Bit19


theorem First.five_unconditional (h : First 5 q z) (hq : 5≤q) : 350000<z := by
  have hz : 142643≤z := h.five_floor le_rfl hq
  have h₀ := h.far hq
  have hn : 4*(q*z)<5*q*z := by rw [mul_assoc];omega
  have h₁ := increasing.monotone (show 4*(q*z)≤5*(q*z) by omega)
  rw [mult_eq,mult_eq 5] at h₁
  have h₂ := (Nat.le_of_mul_le_mul_right h₁ (pos _ (by omega : 0<q*z))).trans_lt h.hd
  have h₃ := Nat.mul_lt_mul_of_pos_right h₂ (pos _ (by omega : 0<z))
  rw [←mult_eq 5 z] at h₃
  have hh := far_q4 h.prior hn (by omega)
  by_contra! hu
  exact h₃.not_ge ((increasing.monotone (Nat.mul_le_mul_left 5 hu)).trans
    (wide_five_1100.trans (Nat.mul_le_mul hh.le (increasing.monotone hz))))

theorem First.five_39m (h : First 5 q z) (hq : 5≤q) (hn : 8*4867500<q*z) :
    1298000<z := by
  have hz := h.five_unconditional hq
  have hz' : 1000000<z := by
    by_contra! hh
    have h₁ := increasing.monotone (show 4*(q*z)≤5*(q*z) by omega)
    rw [mult_eq,mult_eq 5] at h₁
    have h₂ := (Nat.le_of_mul_le_mul_right h₁ (pos _ (by omega : 0<q*z))).trans_lt h.hd
    have h₃ := Nat.mul_lt_mul_of_pos_right h₂ (pos _ (by omega : 0<z))
    rw [←mult_eq 5 z] at h₃
    exact h₃.not_ge ((small_five (by omega) hh).trans (Nat.mul_le_mul_right _
      (large_four h.prior (by rw [mul_assoc];omega : 4*(q*z)≤5*q*z) (by omega)).le))
  by_contra! hu
  exact h.five_anchor (by decide : 0<1622500) (by omega) hn (by decide) (by decide)
    (five_seed.trans (Nat.mul_le_mul_left _ (increasing.monotone hz'.le)))

end A211384Track20
#print axioms A211384Track20.First.five_unconditional
#print axioms A211384Track20.First.five_39m
