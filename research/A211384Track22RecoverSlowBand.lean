import A211384Track22RecoverSlowBase

/-!
# Two slow intervals force a short steep fall before every allowed recovery
-/

namespace A211384Rounding.LastFall

variable {n p q z x y i j u v t b d c k l r s w : ℕ}

theorem FirstTie.slow_middle (h : FirstTie n z (2*z) (3*q))
    (hp : q.Prime) (hz : 6 ≤ z) (hu : 2*z ≤ q)
    (hd : Q 2 (3*q) < Q 2 z) :
    a (3*z) < 2*a (2*z) := by
  have hh := (h.slow_charge hp hz (by omega) hd).2.2.2.2
  have hn := h.binary.1
  have hl := h.lower_odd (by decide : 3 ≤ 3) h.after_two hu (by omega)
  have hm := Nat.mul_lt_mul_of_pos_right (by omega : Q 3 z < 2*Q 2 z)
    (positive (by omega : 0 < z))
  rwa [quot,Nat.mul_assoc,quot] at hm

theorem slow_fall (hs : a z < 2*a b) (ht : a (3*z) < 2*a (2*z))
    (hi : 2*b ≤ i) (hl : 2*i ≤ 3*z) (hb : 0 < b) :
    Q 2 b * Q 2 i < 4*Q 2 z := by
  have hh := Nat.mul_lt_mul_of_pos_left hs (q_pos (by decide : 0 < 2) hb)
  rw [Nat.mul_left_comm (Q 2 b) 2,quot] at hh
  have he := Nat.mul_le_mul_left 2 (term_mono hi)
  have hu := Nat.mul_le_mul_left (Q 2 i) (hh.le.trans he)
  rw [Nat.mul_left_comm (Q 2 i) 2,quot,←Nat.mul_assoc,Nat.mul_comm (Q 2 i)] at hu
  have hv := hu.trans_lt (Nat.mul_lt_mul_of_pos_left ((term_mono hl).trans_lt ht) (by decide))
  apply Nat.lt_of_mul_lt_mul_right (a:=a z)
  rw [Nat.mul_assoc 4,quot]
  omega

end A211384Rounding.LastFall

#print axioms A211384Rounding.LastFall.FirstTie.slow_middle
#print axioms A211384Rounding.LastFall.slow_fall
