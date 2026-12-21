import A211384Track22FiniteReturnTraceMiddle

/-!
# A deficit in the predecessor jump forces a large uncovered portion
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem Peak.return_trace_bound (h : Peak 2 q z) (hz : 26≤z) (hb : 0<b)
    (hs : (test 2 q z).oneSided b) (hf : (test 2 q z).fits b)
    (he : Q 2 (z-1)≤Q 2 z) (hq : z^161≤q^41)
    (hw : StrictBefore (2*q*z))
    (hdpos : 0<d) (hd : Q 2 q∣d*Q z (q-1)) :
    2*(d*tieGap q z+(z-1).primeFactorsList.length)*a (z-1)<d*a z := by
  let g := Nat.gcd (Q 2 q) (Q z (q-1))
  have ht := q_pos (by decide : 0<2) (by have := h.pair.right.large;omega : 0<q)
  have hl := Nat.le_of_dvd hdpos ((residual_spec ht).mpr hd)
  have hh := h.return_trace_middle hz hb hs hf he hq hw (Nat.gcd_dvd_left ..) (Nat.gcd_dvd_right ..)
  have hg := (h.return_tie_band hz hb hs hf he hq).2.2.1
  have ha := Nat.mul_le_mul_right g hl
  unfold g at ha
  rw [residual_mul] at ha
  have hp := Nat.le_trans hg ha
  apply Nat.lt_of_mul_lt_mul_left (a:=Q 2 z*tieGap q z)
  have hx := Nat.mul_lt_mul_of_pos_left hh hdpos
  refine Nat.lt_of_le_of_lt ?_ (Nat.lt_of_lt_of_le hx (Nat.le_of_eq (by ring)))
  rw [←Nat.mul_assoc _ _ (a _),←Nat.mul_assoc d _ (a _)]
  apply Nat.mul_le_mul_right
  rw [Nat.mul_left_comm _ 2,Nat.mul_left_comm d 2]
  apply Nat.mul_le_mul_left
  rw [Nat.mul_add,Nat.mul_add]
  apply Nat.add_le_add
  · exact Nat.le_of_eq (by ring)
  exact Nat.le_trans (Nat.mul_le_mul_right _ hp) (Nat.le_of_eq (by ac_rfl))

end A211384Rounding
#print axioms A211384Rounding.Peak.return_trace_bound
