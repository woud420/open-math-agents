import A211384Track22FiniteReturnLogTerms

/-!
# Fourth powers suffice with a small prime factor
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem Peak.return_tri_quartic (h : Peak 2 q z) (hz : 26≤z)
    (hq : z^4≤q) (hd : 1<d) (hl : d≤z) (hm : 3^m≤z^3) :
    Q 3 d^m*a d≤a q := by
  have hq' := h.pair.right.large
  have hu := Nat.le_mul_of_pos_right (2*q) (by omega : 0<z)
  have hr := Nat.mul_le_mul hm hl
  rw [←Nat.pow_succ] at hr
  have hv : 3^m*(1*d)≤q := by rw [Nat.one_mul];exact Nat.le_trans hr hq
  have ht := h.before.tri_repeat (by decide : 0<3) (by decide) hd (by decide : 0<1)
    (by omega : 3^m*(1*d)<2*q*z)
  have hh := Nat.le_trans ht (term_mono hv)
  rwa [Nat.one_mul] at hh

theorem Peak.return_tri_quartic_price (h : Peak 2 q z) (hz : 26≤z) (hb : 0<b)
    (hs : (test 2 q z).oneSided b) (hf : (test 2 q z).fits b)
    (hq : z^4≤q) (hsf : z.minFac≤63) (hn : z.minFac≠37) (hd : 1<d) (hl : d≤z) :
    Q 3 d*Q z q≤a q := by
  have hr : z<q := Nat.lt_of_lt_of_le
    (by simpa using Nat.pow_lt_pow_right (by omega : 1<z) (by decide : 1<4)) hq
  obtain ⟨m,hm,hw⟩ := h.return_log_terms hz hb hs hf hr hsf hn
  obtain ⟨i,hi,hj,ht,hu⟩ : ∃ i, 1< i ∧ i≤z ∧ Q 3 d≤Q 3 i ∧ packCeiling z≤Q 3 i := by
    have := (return_log_tri hz).1
    rcases Nat.le_total (Q 3 d) (Q 3 (z-1)) with he|he
    · exact ⟨z-1,by omega,by omega,he,by omega⟩
    exact ⟨d,hd,hl,Nat.le_refl _,by omega⟩
  have hv := h.return_tri_quartic hz hq hi hj hm
  have hy := Nat.mul_le_mul (Nat.pow_le_pow_left ht 1)
    (Nat.le_trans hw (Nat.pow_le_pow_left hu m))
  rw [←Nat.pow_add,Nat.pow_one] at hy
  exact Nat.le_trans hy (Nat.le_trans (Nat.le_mul_of_pos_right _ (positive (by omega))) hv)

theorem Peak.return_pack_fourth (h : Peak 2 q z) (hz : 26≤z) (hb : 0<b)
    (hs : (test 2 q z).oneSided b) (hf : (test 2 q z).fits b)
    (hq : z^4≤q) (hsf : z.minFac≤63) (hn : z.minFac≠37) (hd : 1<d) (hl : d≤z) :
    Q 2 d*Q z q≤a q := by
  have hh : Q 2 d≤Q 3 d := by
    apply Nat.le_of_mul_le_mul_right _ (positive (by omega : 0<d))
    rw [quot,quot]
    exact term_mono (by omega)
  exact Nat.le_trans (Nat.mul_le_mul_right _ hh)
    (h.return_tri_quartic_price hz hb hs hf hq hsf hn hd hl)

theorem Peak.return_tie_fourth (h : Peak 2 q z) (hz : 26≤z) (hb : 0<b)
    (hs : (test 2 q z).oneSided b) (hf : (test 2 q z).fits b)
    (he : Q 2 (z-1)≤Q 2 z) (hq : z^4≤q) (hsf : z.minFac≤63) (hn : z.minFac≠37) :
    2∣z ∧ 0<tieGap q z ∧ Q 2 z*tieGap q z≤Q 2 q ∧
      2*tieGap q z*a (z-1)<a z := by
  have hr : z<q := Nat.lt_of_lt_of_le
    (by simpa using Nat.pow_lt_pow_right (by omega : 1<z) (by decide : 1<4)) hq
  exact h.tie_price hz hb hs hf he hr (h.return_pack_fourth hz hb hs hf hq hsf hn (by omega) le_rfl)

theorem Peak.return_strict_fourth (h : Peak 2 q z) (hw : Widest 2 q z) (hz : 26≤z) (hb : 0<b)
    (hs : (test 2 q z).oneSided b) (hf : (test 2 q z).fits b)
    (hq : z^4≤q) (hsf : z.minFac≤63) (hn : z.minFac≠37) (hc : ¬ThreeDistinct z ∨ ¬2∣z) :
    Q 2 z<Q 2 (z-1) := by
  apply Nat.lt_of_not_ge
  intro he
  have ho := (h.return_tie_fourth hz hb hs hf he hq hsf hn).1
  have hr : z<q := Nat.lt_of_lt_of_le
    (by simpa using Nat.pow_lt_pow_right (by omega : 1<z) (by decide : 1<4)) hq
  have := h.tie_even_pair hw hz hb hs hf ho (hc.resolve_right (not_not_intro ho))
  omega

end A211384Rounding
#print axioms A211384Rounding.Peak.return_tri_quartic
#print axioms A211384Rounding.Peak.return_tri_quartic_price
#print axioms A211384Rounding.Peak.return_pack_fourth
#print axioms A211384Rounding.Peak.return_tie_fourth
#print axioms A211384Rounding.Peak.return_strict_fourth
