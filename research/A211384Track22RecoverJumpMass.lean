import A211384Track22RecoverJumpTop

/-!
# A third of the interval endpoint comes from actual quotient decreases
-/

namespace A211384Rounding.LastFall

variable {n p q z x y i j u v t b d c k l r s w : ℕ}

open Finset

theorem FirstTie.fast_core (h : FirstTie n z (2*z) (3*q))
    (hp : q.Prime) (hz : 6630 ≤ z) (hu : 2*z ≤ q)
    (hd : Q 2 (3*q) < Q 2 z) (hb : b=(2*z+2)/3)
    (ht : 2*b ≤ t) (hl : 2*t ≤ 3*z) :
    262144*a z < a t ∧ a t < 3 * ∑ i ∈ Ioc z t, badJump 2 i := by
  have hn := h.binary.1
  have ha := h.slow_base hp (by omega) (by omega) hd
  rw [←hb] at ha
  have hr := double_record
  have hm := h.lower (by decide : 2 ≤ 2) (by decide : 2 < 1473)
    (by omega : 3*1473 ≤ b) (by omega)
  have hv := Nat.mul_le_mul_right (a b) (by omega : 524288 ≤ Q 2 b)
  rw [quot] at hv
  have hf := hv.trans (term_mono ht)
  have hh := jump_cost (by omega : 0 < z) (by decide : 0 < 2) (by omega : z ≤ t)
  have he := (term_mono hl).trans_lt (h.slow_middle hp (by omega) hu hd)
  have hx := hh.trans (Nat.mul_le_mul_right _ he.le)
  rw [Nat.mul_comm 2 (a (2*z)),Nat.mul_assoc] at hx
  have ht' := Nat.le_of_mul_le_mul_left hx (positive (by omega))
  omega

theorem FirstTie.jump_low (h : FirstTie n z (2*z) (3*q))
    (hp : q.Prime) (hz : 6630 ≤ z) (hu : 2*z ≤ q)
    (hd : Q 2 (3*q) < Q 2 z)
    (ht : 262144*a z < a t) (hl : 2*t ≤ 3*z)
    (hi : i ≤ t) (hx : a t ≤ 6*a i) :
    21845*Q 2 i < Q 2 z := by
  have hh := Nat.mul_le_mul_left (Q 2 i) (show 43690*a z < a i by omega).le
  rw [quot] at hh
  have hs := (term_mono (by omega : 2*i ≤ 3*z)).trans_lt
    (h.slow_middle hp (by omega) hu hd)
  rw [←quot 2 z,←Nat.mul_assoc] at hs
  rw [Nat.mul_left_comm,←Nat.mul_assoc] at hh
  have := Nat.lt_of_mul_lt_mul_right (hh.trans_lt hs)
  omega

end A211384Rounding.LastFall

#print axioms A211384Rounding.LastFall.FirstTie.fast_core
#print axioms A211384Rounding.LastFall.FirstTie.jump_low
