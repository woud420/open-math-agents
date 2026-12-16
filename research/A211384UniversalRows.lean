import A211384UniversalProduct
import A211384UniversalTwo

/-!
# Comparison with the first five dilation quotients

The same intervals give a strict inequality Q_p(y)>Q_p(z) for
early z and large y. This obstructs exact least common multiples
at the three smallest prime bases.
-/
namespace A211384Universal.Budget
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy A211384Edge
open A211384GreedyTable.Fifth
set_option maxHeartbeats 5000000
set_option maxRecDepth 48000

variable {x y z p q : ℕ}

private theorem row_step (hx : 4 ≤ x) (hy : 600 ≤ y) (hz : 1≤z)
    (hu : x*y≤2^128) (j c r k : ℕ) (hr : x≤r) (hr' : r*z≤2500000) (hj : 0<j)
    (hc : c*a y ≤ a (j*y))
    (hk : 10^k*(j*y+1)≤3^k*(x*y+1)) (h : table5 (r*z) < (292^k*c)*table5 z) :
    mult x z < mult x y := by
  have hj' := Nat.le_mul_of_pos_left y hj
  have h₀ := climb (hy.trans hj') hu hk
  have h₁ := (Nat.mul_le_mul_left _ hc).trans h₀
  rw [←mul_assoc,mult_eq x y] at h₁
  have h₂ := Nat.le_of_mul_le_mul_right h₁ (pos _ (by omega))
  have h₃ := Nat.le_mul_of_pos_left z (show 0<r by omega)
  rw [table_eq _ (by omega) hr',table_eq _ hz (by omega)] at h
  have h₄ := increasing.monotone (Nat.mul_le_mul_right z hr)
  rw [mult_eq x z] at h₄
  exact (Nat.lt_of_mul_lt_mul_right (h₄.trans_lt h)).trans_le h₂

theorem first_rows (hx : 4≤x) (hy : 600≤y) (hu : x*y≤2^128)
    (hz : z=1 ∧ x≤1139 ∨ z=2 ∧ x≤575 ∨ z=3 ∧ x≤237 ∨ z=5 ∧ x≤87) :
    mult x z < mult x y := by
  have hz' : z=1 ∨ z=2 ∨ z=3 ∨ z=5 := by omega
  have h₀ : 1*a y≤a (1*y) := by simp
  have h₁ : 2*a y≤a (2*y) := by
    rw [mult_eq];exact Nat.mul_le_mul_right _ (mult_lower (by omega) _)
  have h₂ := (third hy ((Nat.le_mul_of_pos_left _ (show 0<x by omega)).trans hu)).le
  have g4 := Nat.mul_le_mul_right y (show 4≤x by omega)
  by_cases h11 : x≤11
  · apply row_step hx hy (by omega) hu 1 1 11 1 (by omega) (by omega) (by decide)
      h₀ (by omega)
    rcases hz' with rfl|rfl|rfl|rfl <;> first | omega | decide +kernel
  have g12 := Nat.mul_le_mul_right y (show 12≤x by omega)
  by_cases h22 : x≤22
  · apply row_step hx hy (by omega) hu 1 1 22 2 (by omega) (by omega) (by decide)
      h₀ (by omega)
    rcases hz' with rfl|rfl|rfl|rfl <;> first | omega | decide +kernel
  have g23 := Nat.mul_le_mul_right y (show 23≤x by omega)
  by_cases h37 : x≤37
  · apply row_step hx hy (by omega) hu 2 2 37 2 (by omega) (by omega) (by decide)
      h₁ (by omega)
    rcases hz' with rfl|rfl|rfl|rfl <;> first | omega | decide +kernel
  have g38 := Nat.mul_le_mul_right y (show 38≤x by omega)
  by_cases h74 : x≤74
  · apply row_step hx hy (by omega) hu 1 1 74 3 (by omega) (by omega) (by decide)
      h₀ (by omega)
    rcases hz' with rfl|rfl|rfl|rfl <;> first | omega | decide +kernel
  have g75 := Nat.mul_le_mul_right y (show 75≤x by omega)
  by_cases h87 : x≤87
  · apply row_step hx hy (by omega) hu 2 2 87 3 (by omega) (by omega) (by decide)
      h₁ (by omega)
    rcases hz' with rfl|rfl|rfl|rfl <;> first | omega | decide +kernel
  have g88 := Nat.mul_le_mul_right y (show 88≤x by omega)
  by_cases h111 : x≤111
  · apply row_step hx hy (by omega) hu 2 2 111 3 (by omega) (by omega) (by decide)
      h₁ (by omega)
    rcases hz' with rfl|rfl|rfl|rfl <;> first | omega | decide +kernel
  have g112 := Nat.mul_le_mul_right y (show 112≤x by omega)
  by_cases h123 : x≤123
  · apply row_step hx hy (by omega) hu 3 20 123 3 (by omega) (by omega) (by decide)
      h₂ (by omega)
    rcases hz' with rfl|rfl|rfl|rfl <;> first | omega | decide +kernel
  have g124 := Nat.mul_le_mul_right y (show 124≤x by omega)
  by_cases h237 : x≤237
  · apply row_step hx hy (by omega) hu 1 1 237 4 (by omega) (by omega) (by decide)
      h₀ (by omega)
    rcases hz' with rfl|rfl|rfl|rfl <;> first | omega | decide +kernel
  by_cases h247 : x≤247
  · apply row_step hx hy (by omega) hu 1 1 247 4 (by omega) (by omega) (by decide)
      h₀ (by omega)
    rcases hz' with rfl|rfl|rfl|rfl <;> first | omega | decide +kernel
  have g248 := Nat.mul_le_mul_right y (show 248≤x by omega)
  by_cases h370 : x≤370
  · apply row_step hx hy (by omega) hu 2 2 370 4 (by omega) (by omega) (by decide)
      h₁ (by omega)
    rcases hz' with rfl|rfl|rfl|rfl <;> first | omega | decide +kernel
  have g371 := Nat.mul_le_mul_right y (show 371≤x by omega)
  by_cases h412 : x≤412
  · apply row_step hx hy (by omega) hu 3 20 412 4 (by omega) (by omega) (by decide)
      h₂ (by omega)
    rcases hz' with rfl|rfl|rfl|rfl <;> first | omega | decide +kernel
  have g413 := Nat.mul_le_mul_right y (show 413≤x by omega)
  by_cases h575 : x≤575
  · apply row_step hx hy (by omega) hu 1 1 575 5 (by omega) (by omega) (by decide)
      h₀ (by omega)
    rcases hz' with rfl|rfl|rfl|rfl <;> first | omega | decide +kernel
  have g576 := Nat.mul_le_mul_right y (show 576≤x by omega)
  by_cases h823 : x≤823
  · apply row_step hx hy (by omega) hu 1 1 823 5 (by omega) (by omega) (by decide)
      h₀ (by omega)
    rcases hz' with rfl|rfl|rfl|rfl <;> first | omega | decide +kernel
  have g824 := Nat.mul_le_mul_right y (show 824≤x by omega)
  apply row_step hx hy (by omega) hu 2 2 1139 5 (by omega) (by omega) (by decide)
      h₁ (by omega)
  rcases hz' with rfl|rfl|rfl|rfl <;> first | omega | decide +kernel

theorem strict_reset (h : TwoBases p q z) (hp : 4≤p) (hq : 600≤q*z)
    (hu : p*q*z≤2^128)
    (hz : z=1 ∧ p≤1139 ∨ z=2 ∧ p≤575 ∨ z=3 ∧ p≤237 ∨ z=5 ∧ p≤87) :
    M (p*q*z)<a (p*q*z) := by
  have he := first_rows hp hq (by rwa [←mul_assoc]) hz
  have h₁ := Nat.le_of_dvd (h.1.pos.trans_le (mult_lower h.2.2.1 _)) (top_dvd p q z)
  rw [top_eq h,mul_assoc p q z,mult_eq p (q*z)]
  exact Nat.mul_lt_mul_of_pos_right (h₁.trans_lt he) (pos _ (by omega))

end A211384Universal.Budget
#print axioms A211384Universal.Budget.first_rows
#print axioms A211384Universal.Budget.strict_reset
