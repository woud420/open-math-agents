import A211384Track22RecoverStepSupply

/-!
# Bounding the product of all periods by the allotted width
-/

namespace A211384Rounding.LastFall

variable {n p q z x y i j u v t b d c k l r s w : ℕ}

variable {h L : ℕ}

def stepWidth (L h : ℕ) := (2^(11*h))^(2^(L/h+1)) * (2^(13*h+1))^(14*L*2^(3*h))

theorem StepWindow.size_bits (h₀ : StepWindow k L h) :
    stepWidth L h ≤ 2^(2^(L/2-2)) := by
  have hh := h₀.depth
  have hl := h₀.low
  have hv := h₀.room.1
  have ht := h₀.small
  have he := h₀.exponents.2.2.1
  have h₁ : 11*h*2^(L/h+1) ≤ 2^(L/2-3) := by
    refine (Nat.mul_le_mul_right _ (show 11*h ≤ 2^h by omega)).trans ?_
    rw [←Nat.pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have h₂ : (13*h+1)*(14*L*2^(3*h)) ≤ 2^(L/2-3) := by
    have hi : 14*L ≤ 2^(h+4) := by rw [Nat.pow_add];omega
    refine (Nat.mul_le_mul (by omega : 13*h+1 ≤ 2^h)
      (Nat.mul_le_mul_right _ hi)).trans ?_
    rw [←Nat.pow_add,←Nat.pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have hu : 2^(L/2-2)=2*2^(L/2-3) := by
    rw [←Nat.pow_succ',show (L/2-3).succ=L/2-2 by omega]
  unfold stepWidth
  rw [←Nat.pow_mul,←Nat.pow_mul,←Nat.pow_add,hu]
  exact Nat.pow_le_pow_right (by decide) (by omega)

theorem StepWindow.total_bits (h₀ : StepWindow k L h) :
    14*L+1 ≤ 2^(L/2-2) ∧ 2^(L/2)=4*2^(L/2-2) := by
  have hl := h₀.low
  have hs := h₀.room.1
  have ht := h₀.small
  have hv := Nat.pow_le_pow_right (by decide : 0 < 2)
    (show h+4 ≤ L/2-2 by omega)
  rw [Nat.pow_add] at hv
  exact ⟨by omega,by rw [show 4=2^2 by decide,←Nat.pow_add,
    show 2+(L/2-2)=L/2 by omega]⟩

theorem StepWindow.period (h₀ : StepWindow k L h) :
    12*stepWidth L h ≤ 2^(k-2) := by
  refine (Nat.mul_le_mul (by decide : 12 ≤ 2^4) h₀.size_bits).trans ?_
  have hv := h₀.total_bits
  have ht := h₀.room
  have hl := h₀.low
  rw [←Nat.pow_add]
  exact Nat.pow_le_pow_right (by decide) (by omega)

theorem StepWindow.price (h₀ : StepWindow k L h) :
    12*k*(12*((2^(11*h))^(L/h+1))) *
      (2*((2^(11*h))^(2^(L/h+1))*(2^(13*h+1))^(14*L*(20*L)))) ≤ 2^(2^(L/2)) := by
  have hh := h₀.depth
  have ht := h₀.small
  have hi := Nat.pow_le_pow_right (by decide : 0 < 2) (show h+5 ≤ 3*h by omega)
  rw [Nat.pow_add] at hi
  have hw := Nat.mul_le_mul_left (14*L) (by omega : 20*L ≤ 2^(3*h))
  have h₁ := Nat.pow_le_pow_right (Nat.two_pow_pos (13*h+1)) hw
  have h₂ := (Nat.mul_le_mul_left _ h₁).trans h₀.size_bits
  refine (Nat.mul_le_mul h₀.primePower (Nat.mul_le_mul_left 2 h₂)).trans ?_
  have hv := h₀.total_bits
  rw [←Nat.pow_succ',←Nat.pow_add]
  exact Nat.pow_le_pow_right (by decide) (by omega)

end A211384Rounding.LastFall

#print axioms A211384Rounding.LastFall.StepWindow.size_bits
#print axioms A211384Rounding.LastFall.StepWindow.total_bits
#print axioms A211384Rounding.LastFall.StepWindow.period
#print axioms A211384Rounding.LastFall.StepWindow.price
