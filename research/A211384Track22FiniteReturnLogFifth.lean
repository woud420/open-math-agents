import A211384Track22FiniteReturnLogTri

/-!
# The fifth power cutoff without a bound on the jump
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

/-- Uniform at every denominator below z, with two spare powers. -/
theorem Peak.return_tri_price (h : Peak 2 q z) (hz : 26≤z) (hb : 0<b)
    (hs : (test 2 q z).oneSided b) (hf : (test 2 q z).fits b)
    (hq : z^5≤q) (hd : 1<d) (hl : d≤z) :
    Q 3 d^2*Q z q≤a q := by
  have hr : z<q := Nat.lt_of_lt_of_le
    (by simpa using Nat.pow_lt_pow_right (by omega : 1<z) (by decide : 1<5)) hq
  obtain ⟨m,hm,hw⟩ := h.return_log_price hz hb hs hf hr
  obtain ⟨i,hi,hj,ht,hu⟩ : ∃ i, 1< i ∧ i≤z ∧ Q 3 d≤Q 3 i ∧ packCeiling z≤Q 3 i := by
    have := (return_log_tri hz).1
    rcases Nat.le_total (Q 3 d) (Q 3 (z-1)) with he|he
    · exact ⟨z-1,by omega,by omega,he,by omega⟩
    exact ⟨d,hd,hl,Nat.le_refl _,by omega⟩
  have hv := h.return_tri_growth hz hq hi hj (by omega : 2*(2+m)≤5*Nat.log 2 z)
  have hy := Nat.mul_le_mul (Nat.pow_le_pow_left ht 2)
    (Nat.le_trans hw (Nat.pow_le_pow_left hu m))
  rw [←Nat.pow_add] at hy
  exact Nat.le_trans hy (Nat.le_trans (Nat.le_mul_of_pos_right _ (positive (by omega))) hv)

theorem Peak.return_pack_fifth (h : Peak 2 q z) (hz : 26≤z) (hb : 0<b)
    (hs : (test 2 q z).oneSided b) (hf : (test 2 q z).fits b)
    (hq : z^5≤q) (hd : 1<d) (hl : d≤z) :
    Q 2 d*Q z q≤a q := by
  have hh : Q 2 d≤Q 3 d := by
    apply Nat.le_of_mul_le_mul_right _ (positive (by omega : 0<d))
    rw [quot,quot]
    exact term_mono (by omega)
  have hv := Nat.pow_le_pow_right (q_pos (by decide : 0<3)
    (by omega : 0<d)) (by decide : 1≤2)
  rw [Nat.pow_one] at hv
  exact Nat.le_trans (Nat.mul_le_mul_right _ (Nat.le_trans hh hv))
    (h.return_tri_price hz hb hs hf hq hd hl)

theorem Peak.return_tie_fifth (h : Peak 2 q z) (hz : 26≤z) (hb : 0<b)
    (hs : (test 2 q z).oneSided b) (hf : (test 2 q z).fits b)
    (he : Q 2 (z-1)≤Q 2 z) (hq : z^5≤q) :
    2∣z ∧ 0<tieGap q z ∧ Q 2 z*tieGap q z≤Q 2 q ∧
      2*tieGap q z*a (z-1)<a z := by
  have hr : z<q := Nat.lt_of_lt_of_le
    (by simpa using Nat.pow_lt_pow_right (by omega : 1<z) (by decide : 1<5)) hq
  exact h.tie_price hz hb hs hf he hr (h.return_pack_fifth hz hb hs hf hq (by omega) le_rfl)

theorem Peak.return_strict_fifth (h : Peak 2 q z) (hw : Widest 2 q z) (hz : 26≤z) (hb : 0<b)
    (hs : (test 2 q z).oneSided b) (hf : (test 2 q z).fits b)
    (hq : z^5≤q) (hc : ¬ThreeDistinct z ∨ ¬2∣z) :
    Q 2 z<Q 2 (z-1) := by
  apply Nat.lt_of_not_ge
  intro he
  have ho := (h.return_tie_fifth hz hb hs hf he hq).1
  have hr : z<q := Nat.lt_of_lt_of_le
    (by simpa using Nat.pow_lt_pow_right (by omega : 1<z) (by decide : 1<5)) hq
  have := h.tie_even_pair hw hz hb hs hf ho (hc.resolve_right (not_not_intro ho))
  omega

end A211384Rounding
#print axioms A211384Rounding.Peak.return_tri_price
#print axioms A211384Rounding.Peak.return_pack_fifth
#print axioms A211384Rounding.Peak.return_tie_fifth
#print axioms A211384Rounding.Peak.return_strict_fifth
