import A211384Track22FiniteReturnBandAll

/-!
# A subquartic threshold for descent from a binary tie
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem Peak.return_tie_band (h : Peak 2 q z) (hz : 26≤z) (hb : 0<b)
    (hs : (test 2 q z).oneSided b) (hf : (test 2 q z).fits b)
    (he : Q 2 (z-1)≤Q 2 z) (hq : z^161≤q^41) :
    2∣z ∧ 0<tieGap q z ∧ Q 2 z*tieGap q z≤Q 2 q ∧
      2*tieGap q z*a (z-1)<a z := by
  exact h.tie_price hz hb hs hf he (return_band_hq h.base hq)
    (h.return_band_all hz hb hs hf hq (by omega) le_rfl)

theorem Peak.return_strict_band (h : Peak 2 q z) (hw : Widest 2 q z) (hz : 26≤z)
    (hb : 0<b) (hs : (test 2 q z).oneSided b) (hf : (test 2 q z).fits b)
    (hq : z^161≤q^41) (hc : ¬ThreeDistinct z ∨ ¬2∣z) :
    Q 2 z<Q 2 (z-1) := by
  apply Nat.lt_of_not_ge
  intro he
  have ho := (h.return_tie_band hz hb hs hf he hq).1
  have hr := return_band_hq h.base hq
  have := h.tie_even_pair hw hz hb hs hf ho (hc.resolve_right (not_not_intro ho))
  omega

theorem Peak.return_band_descent (h : Peak 2 q z) (hw : Widest 2 q z) (hz : 26≤z)
    (hn : ¬Nat.Prime z) (hs : (test 2 q z).oneSided (a (z-1)+2))
    (hq : z^161≤q^41) (he : Q 2 (z-1)≤Q 2 z) (hc : ¬ThreeDistinct z ∨ ¬2∣z) :
    FailedComposite 2 q z ∧ Earlier (2*q*z) := by
  exact h.test_descent hz hn fun hf=>Nat.not_le_of_lt
    (h.return_strict_band hw hz (by omega) hs hf hq hc) he

end A211384Rounding
#print axioms A211384Rounding.Peak.return_tie_band
#print axioms A211384Rounding.Peak.return_strict_band
#print axioms A211384Rounding.Peak.return_band_descent
