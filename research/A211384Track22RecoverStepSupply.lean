import A211384Track22RecoverStepBits

/-!
# The supply of primes and of subsets in each bit window
-/

namespace A211384Rounding.LastFall

variable {n p q z x y i j u v t b d c k l r s w : ℕ}

variable {h L : ℕ}

theorem StepWindow.supply (h₀ : StepWindow k L h) :
    (13*h+1)*(2^(11*h)+2^(3*h)) ≤ 2^(13*h) := by
  have hh := h₀.depth
  have hl := h₀.small
  have hv := h₀.room.1
  have h₁ := Nat.pow_le_pow_right (by decide : 0 < 2) (show 3*h ≤ 11*h by omega)
  have h₂ := Nat.mul_le_mul (show 13*h+1 ≤ 2^h by omega)
    (by omega : 2^(11*h)+2^(3*h) ≤ 2*2^(11*h))
  refine h₂.trans ?_
  rw [←Nat.pow_succ',←Nat.pow_add]
  exact Nat.pow_le_pow_right (by decide) (by omega)

theorem StepWindow.primePower (h₀ : StepWindow k L h) :
    12*k*(12*((2^(11*h))^(L/h+1))) ≤ 2^(14*L) := by
  have h₁ := h₀.exponents.2.2.2
  have hl := h₀.low
  have h₂ := Nat.mul_le_mul (Nat.mul_le_mul (by decide : 12 ≤ 2^4) h₀.right.le)
    (Nat.mul_le_mul_right ((2^(11*h))^(L/h+1)) (by decide : 12 ≤ 2^4))
  refine h₂.trans ?_
  rw [←Nat.pow_mul,←Nat.pow_add,←Nat.pow_add,←Nat.pow_add]
  exact Nat.pow_le_pow_right (by decide) (by omega)

theorem StepWindow.subsets (h₀ : StepWindow k L h) :
    2^(4*h)*(2*2^(8*L)+1)*(2^(20*L)*(12*k*(12*((2^(11*h))^(L/h+1))))) <
      (2^(3*h)).choose (20*L) := by
  have hh := h₀.depth
  have hl := h₀.low
  have hv := h₀.room.1
  have hs : 20*L*16+20*L ≤ 2^(3*h) := by
    have ht := Nat.pow_le_pow_right (by decide : 0 < 2) (show h+9 ≤ 3*h by omega)
    rw [Nat.pow_add] at ht
    have := h₀.small
    omega
  have hk := step_choose hs
  have hf : 2*2^(8*L)+1 ≤ 2^(8*L+2) := by
    rw [Nat.pow_add]
    have := Nat.two_pow_pos (8*L)
    omega
  refine lt_of_le_of_lt (Nat.mul_le_mul (Nat.mul_le_mul_left _ hf)
    (Nat.mul_le_mul_left _ h₀.primePower)) (lt_of_lt_of_le ?_ hk)
  rw [show 16 = 2^4 by decide,←Nat.pow_mul,←Nat.pow_add,←Nat.pow_add,←Nat.pow_add]
  exact (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mpr (by omega)

theorem StepWindow.subset_size (h₀ : StepWindow k L h) :
    (2^(13*h+1))^(14*L*(20*L)) < 2^(2^(4*h)) := by
  have hv := h₀.room.1
  have hh := h₀.depth
  have hl := h₀.small
  have ht := Nat.mul_le_mul (by omega : 13*h+1 ≤ 2^h)
    (Nat.mul_le_mul (Nat.mul_le_mul_left 14 hl.le) (Nat.mul_le_mul_left 20 hl.le))
  rw [←Nat.pow_mul]
  apply (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mpr
  refine ht.trans_lt ?_
  have hh' := Nat.pow_le_pow_right (by decide : 0 < 2) (show 9 ≤ h by omega)
  have hx := Nat.mul_lt_mul_of_pos_right (by omega : 280 < 2^h)
    (Nat.two_pow_pos (3*h))
  rw [←Nat.pow_add,show h+3*h=4*h by omega] at hx
  refine lt_of_eq_of_lt ?_ hx
  rw [show 3*h=h+h+h by omega,Nat.pow_add,Nat.pow_add]
  ring

end A211384Rounding.LastFall

#print axioms A211384Rounding.LastFall.StepWindow.supply
#print axioms A211384Rounding.LastFall.StepWindow.primePower
#print axioms A211384Rounding.LastFall.StepWindow.subsets
#print axioms A211384Rounding.LastFall.StepWindow.subset_size
