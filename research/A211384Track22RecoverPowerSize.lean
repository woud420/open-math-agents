import A211384Track22RecoverPowerSupply

/-!
# Bounding the total cost of a family of smooth denominators with powers
-/

namespace A211384Rounding.LastFall

variable {n p q z x y i j u v t b d c k l r s w : ℕ}

variable {L H m M : ℕ}

theorem power_size (hl : 1024 ≤ L) (hm : m+1 ≤ 4121) :
    (2^(m+1))^(4194304*L*2^(L/4)*2^26) < (2:ℕ)^(2^(L/2)) := by
  have hi := step_bits (show 10 ≤ L/8+1 by omega)
  rw [Nat.add_sub_cancel] at hi
  have hl' : L ≤ 2^(L/8) := by omega
  have hh := Nat.mul_le_mul (hm.trans (by decide : 4121 ≤ 2^13)) (Nat.mul_le_mul_right
    (2^26) (Nat.mul_le_mul_right (2^(L/4)) (Nat.mul_le_mul
      (show 4194304 ≤ 2^22 by decide) hl')))
  rw [←Nat.pow_add,←Nat.pow_add,←Nat.pow_add,←Nat.pow_add] at hh
  rw [←Nat.pow_mul]
  apply Nat.pow_lt_pow_right (by decide)
  exact hh.trans_lt (Nat.pow_lt_pow_right (by decide) (by omega))

theorem PowerWindow.room (h : PowerWindow k L) :
    4194304*L ≤ 2^(3*L/4) ∧ 2^(L/2) ≤ 2^(3*L/4) ∧
    256*2^(3*L/4+2) ≤ k ∧ 8*L ≤ 2^(3*L/4+2) := by
  have hl := h.low
  have hx := h.large.1
  have h₀ : 0 < 2 := by decide
  have h₁ := Nat.pow_le_pow_right h₀ (show 22+L/2 ≤ 3*L/4 by omega)
  rw [Nat.pow_add] at h₁
  have h₂ := Nat.pow_le_pow_right h₀ (show 8+(3*L/4+2) ≤ L by omega)
  rw [Nat.pow_add] at h₂
  exact ⟨(Nat.mul_le_mul_left 4194304 (by omega : L ≤ 2^(L/2))).trans h₁,
    Nat.pow_le_pow_right h₀ (by omega),h₂.trans h.left,
    hx.trans (Nat.pow_le_pow_right h₀ (by omega))⟩

theorem PowerWindow.period (h : PowerWindow k L) (hm : M ≤ 2^(2^(L/2))) :
    12*(2^(2^(3*L/4))*M) ≤ 2^(k-2) := by
  obtain ⟨_,ht,hk,_⟩ := h.room
  rw [Nat.pow_add 2 (3*L/4) 2] at hk
  have hp := Nat.two_pow_pos (3*L/4)
  refine (Nat.mul_le_mul (by decide : 12 ≤ 2^4) (Nat.mul_le_mul_left _ hm)).trans ?_
  rw [←Nat.pow_add,←Nat.pow_add]
  exact Nat.pow_le_pow_right (by decide) (by omega)

theorem PowerWindow.price (h : PowerWindow k L) (hm : M ≤ 2^(2^(L/2))) :
    12*k*(24*2^(2097152*L))*(2*(2^(2^(3*L/4))*M)) ≤ 2^(2^(3*L/4+2)) := by
  obtain ⟨hh,ht,_,_⟩ := h.room
  have hp := Nat.two_pow_pos (3*L/4)
  refine (Nat.mul_le_mul h.weight (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hm))).trans ?_
  rw [←Nat.pow_add,←Nat.pow_succ',←Nat.pow_add,Nat.pow_add 2 (3*L/4) 2]
  exact Nat.pow_le_pow_right (by decide) (by omega)

end A211384Rounding.LastFall

#print axioms A211384Rounding.LastFall.power_size
#print axioms A211384Rounding.LastFall.PowerWindow.room
#print axioms A211384Rounding.LastFall.PowerWindow.period
#print axioms A211384Rounding.LastFall.PowerWindow.price
