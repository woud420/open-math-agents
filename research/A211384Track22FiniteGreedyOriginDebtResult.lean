import A211384Track22FiniteGreedyOriginDebtWeight

/-!
# Two or more actual drops with shared reverse gains, using only the exact overlap terms
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem Peak.origin_debt_reverse (h : Peak p p z) (hn : ¬Nat.Prime z)
    (he : a (p*z)=modulus (p*z)) (hd : 0<d)
    (hw : d^(primeRows z).card*z^k*originDebtCharge p z≤slots p p z*originDebtQ p z) :
    ∃ l,OriginReverse p z 0 d k l := by
  have hz := Nat.zero_lt_of_lt h.base
  have hv := h.origin_debt_contest he hd hw
  obtain ⟨e,he,hh,hm⟩ := origin_contest_min hv
  have he' := Finset.Subset.trans he (Finset.Subset.refl _)
  have hu : ∀ i∈e,originDebtWeight p i*originWeight z d k i*(∏ j∈originPrivate (originRows p) e i,originRawHigh 0 p j) <
      (∏ j∈originPrivate (originRows p) e i,originRawLow 0 p j) ∧
      originWeight z d k i*(∏ j∈originOverlap (originRows p) e i,originRawLow 0 p j) <
      ∏ j∈originOverlap (originRows p) e i,originRawHigh 0 p j := by
    intro i hi
    have hi' := ((origin_caps_iff hz).mp (he' hi)).1
    have hi'' := rise_cut_large h.base (fun h=>hn (prime_iff.mp h)) hi'
    exact hh.both hi (hm _ (Finset.erase_subset ..) (Finset.card_erase_lt_of_mem hi)) rfl
      (h.origin_debt_ratio hi'.1 hi'') (fun _ _=>origin_raw_pos ..)
  have h₁ : OriginPrivateLoss p z 0 d k e :=
    fun i hi=>lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_left _ (origin_debt_weight_pos (Nat.zero_lt_of_lt h.pair.left.large)
      ((origin_caps_iff hz).mp (he' hi)).1.1.1))) (hu i hi).1
  have h₂ : OriginSharedGain p z 0 d k e := fun i hi=>(hu i hi).2
  have h₃ := h₂.width h.pair.left hz hd he' hh.member
  exact ⟨e,h₁.trace h.pair.left hz hd he' h₃,h₂,fun _ hi=>h₂.rise h.pair.left hz hd he' hi⟩

theorem Peak.origin_debt_descent (h : Peak p p z) (hz : 27≤z) (hn : ¬Nat.Prime z)
    (hs : (test p p z).oneSided (a (z-1)+2)) (hd : 0<d)
    (hw : d^(primeRows z).card*z^k*originDebtCharge p z≤slots p p z*originDebtQ p z)
    (hv : ∀ l,¬OriginReverse p z 0 d k l) :
    FailedComposite p p z ∧ Earlier (p*p*z) := by
  apply h.test_descent (by omega) hn
  intro hf
  obtain ⟨_,he,_⟩ := h.step_resets (by omega) (by omega) hs hf
  obtain ⟨l,hl⟩ := h.origin_debt_reverse hn he hd hw
  exact hv l hl

end A211384Rounding
#print axioms A211384Rounding.Peak.origin_debt_descent
#print axioms A211384Rounding.Peak.origin_debt_reverse
