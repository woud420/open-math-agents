import A211384Track22RecoverStepBudget

/-!
# Bit sizes for a uniform choice of smooth factors
-/

namespace A211384Rounding.LastFall

variable {n p q z x y i j u v t b d c k l r s w : ℕ}

variable {h L : ℕ}

theorem step_bits (hh : 10 ≤ h) : 32*h ≤ 2^(h-1) := by
  induction h,hh using Nat.le_induction with
  | base => decide
  | succ h hh ih =>
    rw [show h+1-1=h-1+1 by omega,Nat.pow_succ]
    omega

theorem step_bits_room (hl : 512 ≤ L) : 8*L ≤ 2^(L/2) := by
  have h : 10 ≤ L/2+1 := by omega
  have hh := step_bits h
  rw [Nat.add_sub_cancel] at hh
  omega

structure StepWindow (k L h : ℕ) : Prop where
  low : 512 ≤ L
  left : 2^L ≤ k
  right : k < 2^(L+1)
  small : L < 2^h
  large : 2^(h-1) ≤ L

theorem StepWindow.depth (h₀ : StepWindow k L h) : 10 ≤ h := by
  by_contra! he
  have h₁ := h₀.small
  have h₂ := h₀.low
  have h₃ := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : h ≤ 9)
  omega

theorem StepWindow.room (h₀ : StepWindow k L h) :
    32*h ≤ L ∧ 8*L ≤ 2^(L/2) ∧ 2*2^(L/2) ≤ k := by
  have hl := h₀.low
  refine ⟨(step_bits h₀.depth).trans h₀.large,step_bits_room hl,?_⟩
  rw [←Nat.pow_succ']
  exact (Nat.pow_le_pow_right (by decide) (by omega)).trans h₀.left

theorem StepWindow.exponents (h₀ : StepWindow k L h) :
    h*(L/h) ≤ L ∧ L < h*(L/h+1) ∧ 8*(L/h) ≤ L ∧
    11*h*(L/h+1) ≤ 12*L := by
  have hh := h₀.depth
  have hl := h₀.room.1
  have hv := Nat.mul_div_le L h
  have hu := Nat.lt_div_mul_add (a:=L) (show 0 < h by omega)
  rw [Nat.mul_comm (L/h)] at hu
  have hr := Nat.mul_le_mul_right (L/h) (show 8 ≤ h by omega)
  rw [Nat.mul_succ, Nat.mul_succ,Nat.mul_assoc 11]
  omega

theorem StepWindow.anchor (h₀ : StepWindow k L h) :
    ∃ A B, Anchor A B (2^(8*L)) ((2^(11*h))^(L/h+1)) (2^(11*h))
      ((2^(11*h))^(2^(L/h+1))) := by
  have hh := h₀.depth
  have hl := h₀.low
  have hx := h₀.small
  have hs := h₀.exponents
  have H : L/h ≤ 2^h := (Nat.div_le_self ..).trans hx.le
  have hu := H.trans (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : h ≤ 10*h))
  have hw : 2^(10*h)*2 ≤ 2^(11*h) := by
    rw [←Nat.pow_succ]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have hg := Nat.pow_le_pow_right (by decide : 0 < 2) (show h+1 ≤ 10*h by omega)
  rw [Nat.pow_succ] at hg
  apply step_anchor (Nat.two_pow_pos (10*h)) (by omega)
  · have hf := (Nat.factorial_le_pow (L/h)).trans (Nat.pow_le_pow_left H _)
    refine (Nat.mul_le_mul_left _ hf).trans ?_
    rw [←Nat.pow_mul,←Nat.pow_add,←Nat.pow_mul,Nat.mul_assoc 10]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  exact Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 1 ≤ 8*L)

end A211384Rounding.LastFall

#print axioms A211384Rounding.LastFall.step_bits
#print axioms A211384Rounding.LastFall.step_bits_room
#print axioms A211384Rounding.LastFall.StepWindow.depth
#print axioms A211384Rounding.LastFall.StepWindow.room
#print axioms A211384Rounding.LastFall.StepWindow.exponents
#print axioms A211384Rounding.LastFall.StepWindow.anchor
