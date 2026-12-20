import A211384Track22FiniteTieBoostTwice
import A211384Track22FiniteSquareSeventh

/-!
# High multiplicity pushes the predecessor difference below every fixed power
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem Peak.tie_gap_weight (h : Peak 2 q z) (hz : 26≤z) (hc : 0<c)
    (hs : (test 2 q z).oneSided c) (hf : (test 2 q z).fits c)
    (he : Q 2 (z-1)≤Q 2 z) (hq : z^7≤q) :
    2∣z ∧ 0<tieGap q z ∧ Q 2 z*tieGap q z≤Q 2 q ∧
    tieGap q z^(tieCharged z).card ≤ Q z q ∧
    Q z q ≤ Q 2 z^(2*(3*Nat.log 2 z-1)) := by
  have hr : z<q := Nat.lt_of_lt_of_le
    (by simpa using Nat.pow_lt_pow_right (by omega : 1<z) (by decide : 1<7)) hq
  obtain ⟨ho,hi,ht,_⟩ := h.tie_price hz hc hs hf he hr
    (h.pack_unconditional hz hc hs hf hq (by omega : 1<z) le_rfl)
  refine ⟨ho,hi,ht,?_,?_⟩
  · apply Nat.le_of_mul_le_mul_left _ (Nat.pow_pos (n:=(tieCharged z).card)
      (q_pos (by decide : 0<2) (by omega : 0<z)))
    rw [←Nat.mul_pow]
    exact Nat.le_trans (Nat.pow_le_pow_left ht _)
      (h.tie_pay_all h.pair.right.large (.inr ⟨rfl,ho⟩))
  rw [Nat.pow_mul,Nat.pow_two]
  exact Nat.le_trans (h.tie_weight hz hc hs hf hr)
    (Nat.pow_le_pow_left (Nat.mul_le_mul_left _ he) _)

theorem Peak.tie_gap_tight (h : Peak 2 q z) (hw : Widest 2 q z)
    (hz : 26≤z) (hc : 0<c)
    (hs : (test 2 q z).oneSided c) (hf : (test 2 q z).fits c)
    (he : Q 2 (z-1)≤Q 2 z) (hq : z^7≤q) (ho : 4∣z)
    (hm : s*(3*Nat.log 2 z-1)≤(tieBlocks z).card)
    (hl : 0<s) : tieGap q z^s < Q 2 z := by
  have hr : z<q := Nat.lt_of_lt_of_le
    (by simpa using Nat.pow_lt_pow_right (by omega : 1<z) (by decide : 1<7)) hq
  obtain ⟨_,hi,ht,_,hu⟩ := h.tie_gap_weight hz hc hs hf he hq
  let e := 2*(tieBlocks z).card
  have ht' : 0<3*Nat.log 2 z-1 := by
    have := Nat.log_mono_right (b:=2) hz
    rw [show Nat.log 2 26=4 by decide] at this
    omega
  have hv : 0<e := Nat.mul_pos (by decide) (Nat.lt_of_lt_of_le (Nat.mul_pos hl ht') hm)
  have hp := q_pos (by decide : 0<2) (by omega : 0<z)
  have hh := Nat.le_trans (Nat.pow_le_pow_left ht _) (h.tie_twice hw hr ho)
  rw [Nat.mul_pow] at hh
  have hc' := Nat.mul_lt_mul_of_pos_right
    (Nat.pow_lt_pow_left (by omega : Q 2 z-1<Q 2 z) hv.ne')
    (q_pos (by omega : 0<z) (by omega : 0<q))
  have hj := Nat.lt_of_mul_lt_mul_left (Nat.lt_of_le_of_lt hh hc')
  by_contra! hn
  have hx := Nat.pow_le_pow_left hn (2*(3*Nat.log 2 z-1))
  rw [←Nat.pow_mul,Nat.mul_left_comm s] at hx
  exact Nat.not_le_of_lt hj (Nat.le_trans hu (Nat.le_trans hx
    (Nat.pow_le_pow_right hi (Nat.mul_le_mul_left 2 hm))))

end A211384Rounding
#print axioms A211384Rounding.Peak.tie_gap_weight
#print axioms A211384Rounding.Peak.tie_gap_tight
