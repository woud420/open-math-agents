import A211384Track22FiniteTieBoostVariation
import A211384Track22FiniteSquareCarry

/-!
# Comparing every row at the odd prime with the preceding row
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem Peak.tie_carry (h : Peak 2 q z) (hz : 26≤z) (hc : 0<c)
    (hs : (test 2 q z).oneSided c) (hf : (test 2 q z).fits c)
    (hq : z^7≤q) (hi : 0< i) (hl : i≤z) :
    Q i (q-1)≤Q i q := by
  have hr : z<q := Nat.lt_of_lt_of_le
    (by simpa using Nat.pow_lt_pow_right (by omega : 1<z) (by decide : 1<7)) hq
  have hu := h.pack_unconditional hz hc hs hf hq (by omega : 1<z) le_rfl
  have ht := q_pos (by omega : 0<z) (by omega : 0<q)
  have hv := (h.pack_base hz hc hs hf).2
  have hy := Nat.mul_le_mul_right (Q z q) (by omega : 2≤Q 2 z)
  have he := prime_step h.pair.right (by omega)
  have hm : Q i (q-1)≤a q := by
    apply Nat.le_of_mul_le_mul_right _ (positive (by omega : 0<q-1))
    rw [quot]
    have hw := term_mono (Nat.mul_le_mul hl (Nat.sub_le q 1))
    rw [←quot z q] at hw
    exact Nat.le_trans hw (by rw [Nat.mul_comm (a q)];exact Nat.mul_le_mul_right _ (by omega))
  exact unit_carry hi (by omega) he hm le_rfl

theorem Peak.tie_carry_top (h : Peak 2 q z) (hz : 26≤z) (hc : 0<c)
    (hs : (test 2 q z).oneSided c) (hf : (test 2 q z).fits c) (hq : z^7≤q) :
    Q z (q-1)<Q z q := by
  have hr : z<q := Nat.lt_of_lt_of_le
    (by simpa using Nat.pow_lt_pow_right (by omega : 1<z) (by decide : 1<7)) hq
  have hv := (h.crossing (by omega)).ridge_reset hc hs hf
  have hw := Nat.lt_of_le_of_lt (Nat.mul_le_mul_left 2
    (term_mono (by rw [Nat.mul_sub,Nat.mul_one,Nat.mul_comm z q];omega : z*(q-1)≤q*z-1))) hv.2.2.2
  apply Nat.lt_of_mul_lt_mul_right (a:=a q)
  rw [quot,Nat.mul_comm z q]
  apply Nat.lt_of_le_of_lt _ hw
  rw [←quot z (q-1),Nat.mul_left_comm]
  have := positive (by omega : 0<q-1)
  exact Nat.mul_le_mul_left _ (by rw [prime_step h.pair.right (by omega)];omega)

end A211384Rounding
#print axioms A211384Rounding.Peak.tie_carry
#print axioms A211384Rounding.Peak.tie_carry_top
