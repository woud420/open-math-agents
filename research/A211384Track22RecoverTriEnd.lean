import A211384Track22RecoverRangeCapacity

/-!
# Strict comparison at an endpoint three times a larger index
-/

namespace A211384Rounding.LastFall

variable {n p q z x y i j u v t b d c k l r s w : ℕ}

open PowerLoss

theorem FirstTie.tri_strong (h : FirstTie n z (2*z) (3*q)) (hb : 2 < b)
    (hl : b < z) (hv : 2*z ≤ 3*b) (hu : 2*b ≤ q) :
    Q 2 z + 2 ≤ Q 3 q := by
  have hn := h.binary.1
  have hz := h.after_two
  have hh := h.lower_odd (by decide : 3 ≤ 3) hb hu (by omega)
  have hx := Nat.mul_lt_mul_of_pos_left (strict_index hl)
    (q_pos (by decide : 0 < 2) (by omega : 0 < z))
  rw [quot] at hx
  have hi := hx.trans_le (term_mono hv)
  rw [←quot 3 b] at hi
  have := Nat.lt_of_mul_lt_mul_right hi
  omega

theorem FirstTie.tri_chain (h : FirstTie n z (2*z) (3*q))
    (hz : z < q) :
    Q 2 q < Q 2 (3*q) ∧ Q 2 (3*q) ≤ Q 2 z ∧
    Q 2 z < Q 2 (3*q-1) ∧ Q 3 q < Q 3 (2*q) := by
  obtain ⟨h₁,h₂,h₃⟩ := h.binary_band hz le_rfl (by omega : 3*z ≤ 3*q-1) (by omega)
  have hq := h.after_two
  refine ⟨h₁,h₂,h₃,?_⟩
  apply Nat.lt_of_mul_lt_mul_right (a:=Q 2 q)
  rw [← switch_products 2 3 q (by omega),Nat.mul_comm (Q 3 q)]
  exact Nat.mul_lt_mul_of_pos_right h₁ (q_pos (by decide) (by omega))

end A211384Rounding.LastFall

#print axioms A211384Rounding.LastFall.FirstTie.tri_strong
#print axioms A211384Rounding.LastFall.FirstTie.tri_chain
