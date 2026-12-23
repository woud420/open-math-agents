import A211384Track22RecoverSmoothPower

/-!
# Every interior quotient exceeds the starting record and every later base is below the endpoint
-/

namespace A211384Rounding.LastFall

variable {n p q z x y i j u v t b d c k l r s w : ℕ}

open PowerLoss

theorem FirstTie.binary (h : FirstTie n z (2*z) y) :
    n=2*y ∧ Q 2 y ≤ Q 2 z := by
  have hz := h.after_two
  have ht := h.tight
  have hf := h.floor
  rw [Nat.mul_right_comm 2] at ht
  have hh := Nat.le_of_mul_le_mul_right ht (by omega)
  have hn : n=2*y := by omega
  have hg := h.contact
  rw [hn,←quot 2 y,←quot 2 z,Nat.mul_right_comm (Q 2 y)] at hg
  exact ⟨hn,Nat.le_of_mul_le_mul_right (Nat.le_of_mul_le_mul_right hg
    (positive (by omega))) (positive (by omega))⟩

theorem FirstTie.binary_band (h : FirstTie n z (2*z) y)
    (hb : z < b) (hy : 3*b ≤ y) (ht : 3*z ≤ t) (hl : t < y) :
    Q 2 b < Q 2 y ∧ Q 2 y ≤ Q 2 z ∧ Q 2 z < Q 2 t := by
  have hz := h.after_two
  obtain ⟨hn,hd⟩ := h.binary
  have hh := h.larger hb le_rfl hy (by
    rw [hn,Nat.mul_right_comm 2 b y,Nat.add_mul,Nat.one_mul];omega)
  rw [hn,←quot 2 b,←quot 2 y,Nat.mul_right_comm (Q 2 b)] at hh
  exact ⟨Nat.lt_of_mul_lt_mul_right (Nat.lt_of_mul_lt_mul_right hh),hd,
    h.lower (by decide : 2 ≤ 2) hz ht (by omega)⟩

theorem FirstTie.binary_limit (h : FirstTie n z (2*z) y)
    (hy : 3*z < y) :
    Q 2 y < Q 2 (y-1) ∧
    (Q 2 (y-1)-Q 2 y)*a z < a y-a (y-1) ∧
      Q 2 z-Q 2 y+1 ≤ Q 2 (y-1)-Q 2 y := by
  have hz := h.after_two
  obtain ⟨hn,hd⟩ := h.binary
  have hj := h.lower (by decide : 2 ≤ 2) hz (show 3*z ≤ y-1 by omega) (by omega)
  have hu := (Nat.lt_add_of_pos_right (positive (by decide : 0 < 2))).trans_le
    (old_cost (by decide : 1 < 2) (by omega : 3 ≤ y) (by omega))
  have hh := (Nat.mul_le_mul_left (Q 2 (y-1)-Q 2 y)
    (term_mono (by omega : 2*z ≤ y-1))).trans_lt hu
  rw [←quot 2 z,Nat.mul_left_comm] at hh
  have h₁ := (Nat.mul_le_mul_right _ hd).trans_lt hh
  exact ⟨by omega,Nat.lt_of_mul_lt_mul_left h₁,by omega⟩

end A211384Rounding.LastFall

#print axioms A211384Rounding.LastFall.FirstTie.binary
#print axioms A211384Rounding.LastFall.FirstTie.binary_band
#print axioms A211384Rounding.LastFall.FirstTie.binary_limit
