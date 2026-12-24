import A211384Track22RecoverJumpDivisor
import A211384Track22FiniteRatioPower

/-!
# One threshold for all prime divisors with a bounded index exponent
-/

namespace A211384Rounding.LastFall

variable {n p q z x y i j u v t b d c k l r s w : ℕ}

theorem jump_degree (k : ℕ) : ∃ w, ∀ n z x y t i, FirstTie n z x y →
    w ≤ z → 2*t ≤ 3*z → RestJump z t i → ∀ r s, 1 < r → s.Prime →
    i=r*s → i ≤ s^k → Q r s < 36*(t-z)*(Q r s-Q r (s-1)) := by
  obtain ⟨u,hu⟩ := prior_ratio_large 18 k
  refine ⟨(u+3)^k,?_⟩
  intro n z x y t i h hz hl hj r s hr hs hi he
  have hx := hj.left
  have hy := hj.right
  have hn := h.floor
  have hm := lt_index hr hs.pos
  have hv : u+3 < s := by
    by_contra! hd
    have := Nat.pow_le_pow_left hd k
    omega
  have hb := hu n s 1 h.prior (by decide) (by omega) (by omega)
  rw [one_pow,one_mul] at hb
  have hc := Nat.le_mul_of_pos_right (18*s^k) (positive (by decide : 0 < 1))
  exact hj.factor hr hs (by omega) hi (by omega)

end A211384Rounding.LastFall

#print axioms A211384Rounding.LastFall.jump_degree
