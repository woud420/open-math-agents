import A211384Track22FiniteReturnLogMedium

/-!
# A uniform fourth power threshold for the binary tie obstruction
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

/-- No bound on the jump a(z)/a(z−1), factor count, or least prime. -/
theorem Peak.return_tie_quartic (h : Peak 2 q z) (hz : 26≤z) (hb : 0<b)
    (hs : (test 2 q z).oneSided b) (hf : (test 2 q z).fits b)
    (he : Q 2 (z-1)≤Q 2 z) (hq : z^4≤q) :
    2∣z ∧ 0<tieGap q z ∧ Q 2 z*tieGap q z≤Q 2 q ∧
      2*tieGap q z*a (z-1)<a z := by
  rcases Nat.lt_or_ge z.minFac 64 with hl|hl
  · exact h.return_tie_small hz hb hs hf he hq (.inl (by omega))
  rcases Nat.lt_or_ge z.minFac 4096 with hu|hu
  · exact False.elim (Nat.not_le_of_lt (h.return_rung_strict hz hb hs hf hq hl hu) he)
  exact False.elim (Nat.not_le_of_lt (h.return_ladder_strict hz hb hs hf hq hu) he)

theorem Peak.return_strict_quartic_odd (h : Peak 2 q z) (hz : 26≤z) (hb : 0<b)
    (hs : (test 2 q z).oneSided b) (hf : (test 2 q z).fits b)
    (hq : z^4≤q) (ho : ¬2∣z) :
    Q 2 z<Q 2 (z-1) := by
  exact Nat.lt_of_not_ge fun he=>ho (h.return_tie_quartic hz hb hs hf he hq).1

theorem Peak.return_strict_quartic (h : Peak 2 q z) (hw : Widest 2 q z) (hz : 26≤z)
    (hb : 0<b) (hs : (test 2 q z).oneSided b) (hf : (test 2 q z).fits b)
    (hq : z^4≤q) (hc : ¬ThreeDistinct z ∨ ¬2∣z) :
    Q 2 z<Q 2 (z-1) := by
  apply Nat.lt_of_not_ge
  intro he
  have ho := (h.return_tie_quartic hz hb hs hf he hq).1
  have hr : z<q := Nat.lt_of_lt_of_le
    (by simpa using Nat.pow_lt_pow_right (by omega : 1<z) (by decide : 1<4)) hq
  have := h.tie_even_pair hw hz hb hs hf ho (hc.resolve_right (not_not_intro ho))
  omega

end A211384Rounding
#print axioms A211384Rounding.Peak.return_tie_quartic
#print axioms A211384Rounding.Peak.return_strict_quartic_odd
#print axioms A211384Rounding.Peak.return_strict_quartic
