import A211384Track22RecoverPowerBudget

/-!
# Prime supply and the size of the family of exponents
-/

namespace A211384Rounding.LastFall

variable {n p q z x y i j u v t b d c k l r s w : ℕ}

variable {L H : ℕ}

structure PowerWindow (k L : ℕ) : Prop where
  low : 1024 ≤ L
  left : 2^L ≤ k
  right : k < 2^(L+1)

theorem power_supply (hi : 26 ≤ i) (hn : n+1 ≤ 2^22) (hm : 22+(i+1) ≤ n) :
    (n+1)*(2^i+2^26) ≤ 2^n := by
  have hh : 2^i+2^26 ≤ (2:ℕ)^(i+1) := by
    rw [Nat.pow_succ 2 i,Nat.mul_two]
    exact Nat.add_le_add_left (Nat.pow_le_pow_right (by decide : 0 < 2) hi) _
  refine (Nat.mul_le_mul hn hh).trans ?_
  rw [←Nat.pow_add]
  exact Nat.pow_le_pow_right (by decide : 0 < 2) hm

theorem PowerWindow.large (h : PowerWindow k L) : 8*L ≤ 2^(L/2) ∧ 2^(L/2) ≤ k := by
  exact ⟨step_bits_room (by have := h.low;omega),
    (Nat.pow_le_pow_right (by decide) (Nat.div_le_self ..)).trans h.left⟩

theorem PowerWindow.weight (h : PowerWindow k L) :
    12*k*(24*2^(2097152*L)) ≤ 2^(4194304*L) := by
  have hl := h.low
  have ht := Nat.mul_le_mul (Nat.mul_le_mul (by decide : 12 ≤ 2^4) h.right.le)
    (Nat.mul_le_mul_right (2^(2097152*L)) (by decide : 24 ≤ 2^5))
  rw [←Nat.pow_add,←Nat.pow_add,←Nat.pow_add] at ht
  exact ht.trans (Nat.pow_le_pow_right (by decide) (by omega))

theorem power_tilt (hl : 1024 ≤ L) : 2*2^(2097152*L)+1 ≤ 2^(4194304*L) := by
  have hx := Nat.two_pow_pos (2097152*L)
  have hh := Nat.pow_le_pow_right (by decide : 0 < 2)
    (show 2097152*L+2 ≤ 4194304*L by omega)
  rw [Nat.pow_add] at hh
  omega

theorem power_subsets (hl : 1024 ≤ L) (hh : H=4194304*L) (hr : r ≤ 2^H) :
    2^(L/2)*(2*2^H+1)*((2^26*2^(L/4)+1)*r)^2 < (2^(L/4))^(2^26) := by
  have h₁ := Nat.two_pow_pos H
  have h₂ := Nat.two_pow_pos (26+L/4)
  have h₃ : 2*2^H+1 ≤ 2^(H+2) := by rw [Nat.pow_add];omega
  have h₄ : 2^26*2^(L/4)+1 ≤ 2^(26+L/4+1) := by rw [←Nat.pow_add,Nat.pow_succ];omega
  apply lt_of_le_of_lt (Nat.mul_le_mul (Nat.mul_le_mul_left _ h₃)
    (Nat.pow_le_pow_left (Nat.mul_le_mul h₄ hr) _))
  rw [←Nat.pow_add,←Nat.pow_add,←Nat.pow_mul,←Nat.pow_add,←Nat.pow_mul]
  exact Nat.pow_lt_pow_right (by decide) (by omega)

end A211384Rounding.LastFall

#print axioms A211384Rounding.LastFall.power_supply
#print axioms A211384Rounding.LastFall.PowerWindow.large
#print axioms A211384Rounding.LastFall.PowerWindow.weight
#print axioms A211384Rounding.LastFall.power_tilt
#print axioms A211384Rounding.LastFall.power_subsets
