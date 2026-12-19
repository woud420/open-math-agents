import A211384Track22InterpPackWidths

/-!
# Monotonicity of the doubling quotient throughout the final block
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}

theorem Peak.pack_floor (h : Peak 2 q z) (hz : 26≤z) (hb : 0<b)
    (hs : (test 2 q z).oneSided b) (hf : (test 2 q z).fits b)
    (hl : q*(z-1)≤i) :
    Q q z*a (z-1)≤a i := by
  exact Nat.le_trans (Nat.mul_le_mul_right _ (Nat.le_of_lt (h.halving_binary hz hb hs hf).1))
    (by rw [quot];exact term_mono hl)

theorem Peak.pack_top (h : Peak 2 q z) (hz : 26≤z) (hb : 0<b)
    (hs : (test 2 q z).oneSided b) (hf : (test 2 q z).fits b)
    (he : Q 2 (z-1)≤Q 2 z) (hl : q*(z-1)≤i) (hu : i<q*z) :
    2*Q 2 i*a (z-1)<Q 2 z*a z := by
  have hh := ((h.strict_or_half hz hb hs hf).1.resolve_left (Nat.not_lt_of_ge he)).2.1
  have hv := Nat.mul_le_mul_left (Q 2 i) (h.pack_floor hz hb hs hf hl)
  rw [quot] at hv
  have ht := gap (Nat.mul_le_mul_left 2 (Nat.le_of_lt hu))
  have hw := Nat.lt_of_le_of_lt hv (by omega : a (2*i)<a (2*(q*z)))
  rw [Nat.mul_left_comm (Q 2 i),←quot,←quot q z,Nat.mul_left_comm (Q 2 (q*z))] at hw
  have ha := Nat.lt_of_mul_lt_mul_left hw
  rw [hh,Nat.mul_assoc,Nat.mul_assoc]
  exact Nat.mul_lt_mul_of_pos_left ha (by decide)

theorem pack_decrease (hl : q*(z-1)≤i) (hh : i≤j) (hu : j<q*z)
    (hd : Q 2 j<Q 2 i) :
    a i≤Q 2 j*interior q z := by
  have hv := Nat.mul_le_mul_right (a i) (by omega : Q 2 j+1≤Q 2 i)
  rw [Nat.succ_mul,quot] at hv
  have ht := term_mono (Nat.mul_le_mul_left 2 hh)
  rw [←quot 2 j] at ht
  have ha := Nat.mul_le_mul_left (Q 2 j) (term_mono hl)
  have hb := Nat.mul_le_mul_left (Q 2 j) (term_mono (by omega : j≤q*z-1))
  rw [interior,Nat.mul_sub]
  omega

theorem Peak.pack_ordered (h : Peak 2 q z) (hz : 26≤z) (hb : 0<b)
    (hs : (test 2 q z).oneSided b) (hf : (test 2 q z).fits b)
    (he : Q 2 (z-1)≤Q 2 z) (hq : 29≤q)
    (hj : a z≤24*Q 2 z*(a (z-1))^2)
    (hl : q*(z-1)≤i) (hh : i≤j) (hu : j<q*z) :
    Q 2 i≤Q 2 j := by
  apply Nat.le_of_not_lt
  intro hd
  have hn := lt_index (by decide : 1<2) (Nat.mul_pos (by omega : 0<q) (by omega : 0<z))
  rw [←Nat.mul_assoc] at hn
  have hm := h.before.pack_multiplier (h.pack_base hz hb hs hf).1 hq hn
  have hp := ((h.strict_or_half hz hb hs hf).1.resolve_left (Nat.not_lt_of_ge he)).2.2
  have hj' := Nat.le_trans (Nat.mul_le_mul_right (a (z-1)) hm)
    (Nat.le_trans (h.pack_floor hz hb hs hf hl) (pack_decrease hl hh hu hd))
  have hw := Nat.mul_le_mul_left (Q 2 z) hj'
  rw [Nat.mul_left_comm (Q 2 z) (Q 2 j)] at hw
  have ht := Nat.le_trans hw (Nat.mul_le_mul_left _ (Nat.le_of_lt hp))
  rw [show Q 2 z*(12*(Q 2 z*a (2*q))*a (z-1))=
    12*Q 2 z*Q 2 z*a (z-1)*a (2*q) by ac_rfl] at ht
  have hc := Nat.le_of_mul_le_mul_right ht (positive (by omega : 0<2*q))
  have hb' := h.pack_top hz hb hs hf he (Nat.le_trans hl hh) hu
  apply Nat.not_le_of_lt hb'
  apply Nat.le_trans (Nat.mul_le_mul_left _ hj)
  rw [Nat.pow_two,show 24=2*12 by decide]
  exact Nat.le_trans (Nat.le_of_eq (by ac_rfl))
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 hc))

end A211384Rounding
#print axioms A211384Rounding.Peak.pack_floor
#print axioms A211384Rounding.Peak.pack_top
#print axioms A211384Rounding.pack_decrease
#print axioms A211384Rounding.Peak.pack_ordered
