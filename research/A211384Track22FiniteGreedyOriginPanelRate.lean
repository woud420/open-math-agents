import A211384Track22FiniteGreedyOriginPanelExact

/-!
# At least two prime deletions with no restriction on common factors or multipliers
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

def OriginPanelSet (p q z b d k : Nat) (l : Finset Nat) :=
  l⊆primeRows z ∧ 2≤l.card ∧
    OriginPanelMin (originLowD p z b) (originLeafD q b)
      (originCrown p q) (originWeight z d k) d l

theorem Peak.origin_panel (h : Peak p q z) (hz : 27≤z) (hn : ¬Nat.Prime z)
    (hs : (test p q z).oneSided (a (z-1)+2)) (hf : (test p q z).fits (a (z-1)+2))
    (hd : 0<d) (hw : d^(primeRows z).card*z^k*originCombined p q z b≤d*slots p q z) :
    ∃ l,OriginPanelSet p q z b d k l := by
  have hz' := Nat.zero_lt_of_lt h.base
  obtain ⟨ha,hb,hc⟩ := h.step_resets (by omega) (by omega) hs hf
  have hu := Nat.mul_lt_mul_of_pos_left (origin_panel_cover h.pair.left h.pair.right h.base ha hb hc b) hd
  have hv : OriginPanel (originLowD p z b) (originLeafD q b)
      (originCrown p q) (originWeight z d k) d (primeRows z) := by
    unfold OriginPanel
    apply Nat.lt_of_mul_lt_mul_right (a:=originCombined p q z b)
    rw [Nat.mul_right_comm _ _ (originCombined p q z b)]
    apply lt_of_le_of_lt (Nat.mul_le_mul_right _
      (le_trans (Nat.mul_le_mul_right _ (origin_all_weight hz' d k)) hw))
    convert hu using 1 <;> ac_rfl
  obtain ⟨l,hl,ht⟩ := origin_panel_min ((h.origin_caps_nonempty hz hs hf).mono
    (Finset.filter_subset ..)) hv
  refine ⟨l,hl,ht.width ?_,ht⟩
  intro i hi
  have hr := ((prime_rows_iff hz').mp (hl hi)).2.large
  exact Nat.mul_le_mul (Nat.le_mul_of_pos_right _ (Nat.pow_pos (Nat.zero_lt_of_lt hr)))
    (h.origin_panel_cell hn (hl hi) b)

theorem Peak.origin_panel_rate (h : Peak p q z) (hz : 129≤z) (hn : ¬Nat.Prime z)
    (hs : (test p q z).oneSided (a (z-1)+2)) (hf : (test p q z).fits (a (z-1)+2))
    (hh : a (z-1)<2*(slots p q z+1)) (hb : 72≤jointBits z) (hq : q≤z)
    (hk : (2*z^k)^2≤a (z-1)) :
    ∃ l,OriginPanelSet p q z (originRateCut z) (originRate z) k l := by
  have hp := Nat.zero_lt_of_lt h.pair.left.large
  have hq' := Nat.zero_lt_of_lt h.pair.right.large
  have hu := h.before.origin_combined_rate p hq' hq hz
    (Nat.le_mul_of_pos_left z (Nat.mul_pos hp hq')) h.base hb
  have he : 0<originRate z := Nat.two_pow_pos _
  apply h.origin_panel (by omega) hn hs hf he
  apply le_trans _ (Nat.le_mul_of_pos_left _ he)
  have hx := origin_product_le hk hu
  rw [Nat.mul_assoc 2,←Nat.mul_assoc (z^k),Nat.mul_comm (z^k)] at hx
  omega

end A211384Rounding
#print axioms A211384Rounding.Peak.origin_panel_rate
