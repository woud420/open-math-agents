import A211384Track22FiniteGreedyOriginReversePick

/-!
# Either a shared reverse multiplier on every row or an arbitrarily prescribed number of private drops
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

def originReverseCost (p z b d k s : Nat) :=
  d^(primeRows z).card*z^k*originRawTax p z b^(s+1)

def OriginReverseOr (p z b d k s : Nat) :=
  (∃ l,OriginReverse p z b d k l) ∨
    (∃ l,s<l.card ∧ OriginRawTrace p z b d k l)

theorem Peak.origin_reverse_or (h : Peak p p z) (hz : 27≤z) (hc : ¬Nat.Prime z)
    (hs : (test p p z).oneSided (a (z-1)+2))
    (hf : (test p p z).fits (a (z-1)+2)) (hd : 0<d)
    (h₁ : 0<s) (hw : originReverseCost p z b d k s≤slots p p z) :
    OriginReverseOr p z b d k s := by
  have h₀ := Nat.zero_lt_of_lt h.base
  have he := (h.step_resets (by omega) (by omega) hs hf).2.1
  have hv : ∏ i∈originCaps p z,originWeight z d k i ≤ d^(primeRows z).card*z^k := by
    unfold originWeight
    rw [Finset.prod_mul_distrib,Finset.prod_const]
    exact Nat.mul_le_mul (Nat.pow_le_pow_right hd (Finset.card_filter_le _ _))
      (origin_cap_weight h₀ p k (Finset.Subset.refl _))
  have hu := h.origin_raw_total he b
  have ht : OriginRawContest (originRows p) (originRawLow b p) (originRawHigh b p)
      (originWeight z d k) (originRawTax p z b^s) (originCaps p z) := by
    unfold OriginRawContest
    apply Nat.lt_of_mul_lt_mul_left (a:=originRawTax p z b)
    have hh := lt_of_le_of_lt (Nat.mul_le_mul_right _
      (le_trans (Nat.mul_le_mul_right _ hv) hw)) hu
    unfold originBoard at hh
    rw [Nat.pow_succ] at hh
    convert hh using 1 <;> ac_rfl
  obtain ⟨l,hl,hh,hn⟩ := origin_raw_contest_min ht

  by_cases hs' : l.card≤s
  · obtain ⟨e,_,he⟩ := h.origin_reverse_pick hc hd hl hs' hh
    exact .inl ⟨e,he⟩
  have hv' : OriginPrivateLoss p z b d k l :=
    fun _ hi=>hh.private_part hi (hn _ (Finset.erase_subset ..) (Finset.card_erase_lt_of_mem hi))
  exact .inr ⟨l,Nat.lt_of_not_ge hs',hv'.trace h.pair.left h₀ hd hl (by omega)⟩

end A211384Rounding
#print axioms A211384Rounding.Peak.origin_reverse_or
