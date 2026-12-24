import A211384Track22RecoverSlowBand

/-!
# A slow interval at the larger prime when it exceeds twice the base
-/

namespace A211384Rounding.LastFall

variable {n p q z x y i j u v t b d c k l r s w : ℕ}

theorem FirstTie.slow_side (h : FirstTie n z (2*z) (3*q))
    (hp : q.Prime) (hz : 6 ≤ z) (hu : 2*z ≤ q)
    (hd : Q 2 (3*q) < Q 2 z) :
    a (3*q/2) < 2*a q ∧ a (3*q/2) < 4*a (2*z) := by
  have hn := h.binary.1
  have hh := (h.slow_charge hp hz (by omega) hd).2.2.2.2
  have hl := h.lower (by decide : 2 ≤ 2) h.after_two
    (by omega : 3*z ≤ 3*q/2) (by omega)
  have ht := Nat.mul_lt_mul_of_pos_right (by omega : Q 2 z < Q 2 (3*q/2))
    (positive (by omega : 0 < 3*q/2))
  rw [quot] at ht
  have hv := Nat.mul_le_mul_right (a q) hh
  rw [quot,Nat.mul_comm 2 (Q 2 z),Nat.mul_assoc] at hv
  have hw := Nat.lt_of_mul_lt_mul_left
    (ht.trans_le ((term_mono (by omega : 2*(3*q/2) ≤ 3*q)).trans hv))
  have hb := h.box.2
  have := (term_mono (by omega : q ≤ 3*z)).trans_lt (h.slow_middle hp hz hu hd)
  exact ⟨hw,by omega⟩

theorem FirstTie.slow_long (h : FirstTie n z (2*z) (3*q))
    (hp : q.Prime) (hz : 6 ≤ z) (hu : 2*z ≤ q)
    (hd : Q 2 (3*q) < Q 2 z) (hi : 2*((2*z+2)/3) ≤ i) (hl : 4*i ≤ 3*q) :
    Q 2 ((2*z+2)/3) * Q 2 i < 8*Q 2 z := by
  have hs := h.slow_base hp hz (by omega) hd
  have ht := (h.slow_side hp hz hu hd).2
  let b := (2*z+2)/3
  have hb : 0 < b := by unfold b;omega
  have hh := Nat.mul_lt_mul_of_pos_left hs (q_pos (by decide : 0 < 2) hb)
  rw [Nat.mul_left_comm (Q 2 b) 2,quot] at hh
  have he := Nat.mul_le_mul_left 2 (term_mono hi)
  have hu' := Nat.mul_le_mul_left (Q 2 i) (hh.le.trans he)
  rw [Nat.mul_left_comm (Q 2 i) 2,quot,←Nat.mul_assoc,Nat.mul_comm (Q 2 i)] at hu'
  have hv := hu'.trans_lt (Nat.mul_lt_mul_of_pos_left
    ((term_mono (by omega : 2*i ≤ 3*q/2)).trans_lt ht) (by decide))
  apply Nat.lt_of_mul_lt_mul_right (a:=a z)
  rw [Nat.mul_assoc 8,quot]
  change Q 2 b * Q 2 i * a z < _
  omega

end A211384Rounding.LastFall

#print axioms A211384Rounding.LastFall.FirstTie.slow_side
#print axioms A211384Rounding.LastFall.FirstTie.slow_long
