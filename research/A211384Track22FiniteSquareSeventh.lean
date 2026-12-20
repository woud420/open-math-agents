import A211384Track22FiniteSquarePolynomial
import A211384Track22InterpTieEven

/-!
# A support-independent cutoff for the two equal doubling quotients

The two quotients Q₂(z−1) and Q₂(z) together control the ceiling. Both
are paid for by doubling at odd multiples below q. In particular the
seventh-power cutoff needs no extra bound on the jump at z.
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

private theorem Peak.price_below (h : Peak 2 q z) (hz : 26≤z)
    (hq : z^7≤q) (hd : 1<d) (hl : d≤z) :
    Q 2 d^(6*Nat.log 2 z-1)≤a q := by
  have hr : z<q := Nat.lt_of_lt_of_le
    (by simpa only [Nat.pow_one] using Nat.pow_lt_pow_right (by omega : 1<z) (by decide : 1<7)) hq
  have hm := Nat.le_log_of_pow_le (by decide : 1<2) (by omega : 2^1≤z)
  have hi := Nat.mul_le_mul (Nat.pow_le_pow_left
    (Nat.pow_log_le_self 2 (by omega : z≠0)) 6) hl
  rw [←Nat.pow_mul,Nat.mul_comm (Nat.log 2 z),←Nat.pow_succ] at hi
  have ht : 2^(6*Nat.log 2 z-1)*((1+1)*d)≤q+d := by
    rw [←Nat.mul_assoc,←Nat.pow_succ,Nat.succ_eq_add_one,Nat.sub_add_cancel (by omega : 1≤6*Nat.log 2 z)]
    exact Nat.le_trans hi (Nat.le_trans hq (Nat.le_add_right ..))
  have hx := Nat.mul_lt_mul_of_pos_right (by decide : 1<2) (by omega : 0<q)
  have hy := Nat.le_mul_of_pos_right (2*q) (by omega : 0<z)
  have he := h.before.repeat_odd hd (by decide : 0<1) (by decide) ht (by omega)
  exact Nat.le_trans (Nat.le_mul_of_pos_right _ (positive (by omega))) he

theorem Peak.pack_unconditional (h : Peak 2 q z) (hz : 26≤z) (hb : 0<b)
    (hs : (test 2 q z).oneSided b) (hf : (test 2 q z).fits b)
    (hq : z^7≤q) (hd : 1<d) (hl : d≤z) :
    Q 2 d*Q z q≤a q := by
  have hr : z<q := Nat.lt_of_lt_of_le
    (by simpa only [Nat.pow_one] using Nat.pow_lt_pow_right (by omega : 1<z) (by decide : 1<7)) hq
  have hi : ∃ i, 1 < i ∧ i≤z ∧ Q 2 d≤Q 2 i ∧ Q 2 z≤Q 2 i ∧ Q 2 (z-1)≤Q 2 i := by
    rcases Nat.le_total (Q 2 d) (Q 2 z) with he|he
    · rcases Nat.le_total (Q 2 z) (Q 2 (z-1)) with ht|ht
      · exact ⟨z-1,by omega,by omega,by omega,by omega,by omega⟩
      exact ⟨z,by omega,by omega,by omega,by omega,by omega⟩
    rcases Nat.le_total (Q 2 d) (Q 2 (z-1)) with ht|ht
    · exact ⟨z-1,by omega,by omega,by omega,by omega,by omega⟩
    exact ⟨d,by omega,by omega,by omega,by omega,by omega⟩
  obtain ⟨i,hi,hj,ht,hu,hv⟩ := hi
  have hk := h.price_below hz hq hi hj
  have ha := Nat.mul_le_mul_right (a (z-1)) hv
  rw [quot] at ha
  have he := pack_ceiling_price hz (by decide : 0<1) (by
    rw [Nat.one_mul];exact Nat.le_trans (term_mono (by omega)) ha : 1*a z≤Q 2 i*a (z-1))
  have hh := Nat.mul_le_mul_right (Q 2 i) hu
  rw [←Nat.pow_two] at hh
  have hm := Nat.pow_le_pow_left (by omega : packCeiling z≤Q 2 i^2) (3*Nat.log 2 z-1)
  rw [←Nat.pow_mul] at hm
  have hw := Nat.mul_le_mul ht (Nat.le_trans (h.pack_log hz hb hs hf hr) hm)
  rw [←Nat.pow_succ',Nat.succ_eq_add_one] at hw
  have := Nat.le_log_of_pow_le (by decide : 1<2) (by omega : 2^1≤z)
  exact Nat.le_trans hw (by rwa [show 2*(3*Nat.log 2 z-1)+1=6*Nat.log 2 z-1 by omega])

theorem Peak.pack_even (h : Peak 2 q z) (hz : 26≤z) (hb : 0<b)
    (hs : (test 2 q z).oneSided b) (hf : (test 2 q z).fits b)
    (he : Q 2 (z-1)≤Q 2 z) (hq : z^7≤q) :
    2∣z ∧ 0<tieGap q z ∧ Q 2 z*tieGap q z≤Q 2 q ∧
      2*tieGap q z*a (z-1)<a z := by
  have hr : z<q := Nat.lt_of_lt_of_le
    (by simpa only [Nat.pow_one] using Nat.pow_lt_pow_right (by omega : 1<z) (by decide : 1<7)) hq
  exact h.tie_price hz hb hs hf he hr (h.pack_unconditional hz hb hs hf hq (by omega) (by omega))

theorem Peak.pack_seven_strict (h : Peak 2 q z) (hw : Widest 2 q z) (hz : 26≤z) (hb : 0<b)
    (hs : (test 2 q z).oneSided b) (hf : (test 2 q z).fits b)
    (hq : z^7≤q) (hc : ¬ThreeDistinct z ∨ ¬2∣z) :
    Q 2 z<Q 2 (z-1) := by
  apply Nat.lt_of_not_ge
  intro he
  have ho := (h.pack_even hz hb hs hf he hq).1
  have hr : z<q := Nat.lt_of_lt_of_le
    (by simpa only [Nat.pow_one] using Nat.pow_lt_pow_right (by omega : 1<z) (by decide : 1<7)) hq
  have := h.tie_even_pair hw hz hb hs hf ho (hc.resolve_right (by omega))
  omega

end A211384Rounding
#print axioms A211384Rounding.Peak.pack_unconditional
#print axioms A211384Rounding.Peak.pack_even
#print axioms A211384Rounding.Peak.pack_seven_strict
