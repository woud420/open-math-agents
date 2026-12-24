import A211384Track22RecoverJumpDegree

/-!
# The record before a strict loss controls the depth of the selected fall
-/

namespace A211384Rounding.LastFall

variable {n p q z x y i j u v t b d c k l r s w : ℕ}

theorem FirstTie.jump_record (h : FirstTie n z (2*z) (3*q))
    (hp : q.Prime) (hz : 6 ≤ z) (hu : 2*z ≤ q) (hd : Q 2 (3*q) < Q 2 z)
    (ht : 2*((2*z+2)/3) ≤ t) (hl : 2*t ≤ 3*z) (hj : RestJump z t i) :
    Q 2 ((2*z+2)/3) * Q 2 i < 72 * Q 2 z := by
  let b := (2*z+2)/3
  have hb : 0 < b := by unfold b;omega
  have ha := h.slow_base hp hz (by omega) hd
  have hh := Nat.mul_lt_mul_of_pos_left ha (q_pos (by decide : 0 < 2) hb)
  rw [Nat.mul_left_comm (Q 2 b) 2,quot] at hh
  have he := Nat.mul_le_mul_left 2 ((term_mono ht).trans hj.term)
  have hx := Nat.mul_le_mul_left (Q 2 i) (hh.le.trans he)
  rw [Nat.mul_left_comm (Q 2 i) 2,Nat.mul_left_comm (Q 2 i) 18,quot,←Nat.mul_assoc,
    Nat.mul_comm (Q 2 i)] at hx
  have hi := hj.right
  have hs := (term_mono (by omega : 2*i ≤ 3*z)).trans_lt (h.slow_middle hp hz hu hd)
  apply Nat.lt_of_mul_lt_mul_right (a:=a z)
  rw [Nat.mul_assoc 72,quot]
  change Q 2 b * Q 2 i * a z < _
  omega

end A211384Rounding.LastFall

#print axioms A211384Rounding.LastFall.FirstTie.jump_record
