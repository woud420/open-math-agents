import A211384Track22ActualSixMod

/-!
# Explicit interval bounds at all three exceptional ratios
-/

namespace A211384Rounding.LastFall

variable {n p q z x y i j u v t b d c k l r s w : ℕ}

theorem FirstTilt.six_interval_bound (h : FirstTilt n z (2*z) (3*z))
    (hp : z.Prime) (hz : 150 ≤ z) (hu : Q 2 z ≤ Q 2 (3*z-1))
    (hb : 1 < b) (hl : b < z) (ht : 2*z ≤ 3*b) :
    7*a z < 23*a b ∧
    (Q 3 z = 2*Q 2 z → 21*a z < 46*a b) ∧
    (2*Q 3 z = 3*Q 2 z → 7*a z < 11*a b) := by
  have hh := h.six_earlier_prime hp hb hl ht
  have hw := h.six_binary_bound hz
  have hd := h.six_loss
  have hm := h.six_options hp hu
  have cmp (u v : ℕ) (hx : 0 < u) (he : u*Q 3 (2*z) ≤ (Q 2 z-3)*v) : u*a z < v*a b := by
    have h₁ := Nat.mul_lt_mul_of_pos_left hh hx
    rw [Nat.mul_left_comm u,←Nat.mul_assoc u (Q 3 (2*z))] at h₁
    have h₂ := h₁.trans_le (Nat.mul_le_mul_right _ he)
    rw [Nat.mul_assoc (Q 2 z-3)] at h₂
    exact Nat.lt_of_mul_lt_mul_left h₂
  exact ⟨cmp 7 23 (by decide) (by omega),fun h₁ => cmp 21 46 (by decide) (by omega),fun h₂ => cmp 7 11 (by decide) (by omega)⟩

end A211384Rounding.LastFall

#print axioms A211384Rounding.LastFall.FirstTilt.six_interval_bound
