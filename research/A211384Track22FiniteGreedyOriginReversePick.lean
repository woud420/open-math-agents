import A211384Track22FiniteGreedyOriginReverseShared

/-!
# A bounded family can pay the full individual price at every retained row
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

variable {l : Finset Nat}

theorem Peak.origin_reverse_pick (h : Peak p p z) (hn : ¬Nat.Prime z) (hd : 0<d)
    (hl : l⊆originCaps p z) (hs : l.card≤s)
    (hx : OriginRawContest (originRows p) (originRawLow b p) (originRawHigh b p)
      (originWeight z d k) (originRawTax p z b^s) l) :
    ∃ e⊆l,OriginReverse p z b d k e := by
  have hz := Nat.zero_lt_of_lt h.base
  let T := originRawTax p z b
  let W := originWeight z d k
  have ht : 0<T := Nat.pow_pos (origin_raw_fee_pos ..)
  have hv : OriginContest (originRows p) (originRawLow b p) (originRawHigh b p)
      (fun i=>T*W i) l := by
    unfold OriginContest
    rw [Finset.prod_mul_distrib,Finset.prod_const]
    exact lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right ht hs))) hx
  obtain ⟨e,he,hh,hm⟩ := origin_contest_min hv
  have he' := Finset.Subset.trans he hl
  have hu : ∀ i∈e,T*W i*(∏ j∈originPrivate (originRows p) e i,originRawHigh b p j) <
      (∏ j∈originPrivate (originRows p) e i,originRawLow b p j) ∧
      W i*(∏ j∈originOverlap (originRows p) e i,originRawLow b p j) <
      ∏ j∈originOverlap (originRows p) e i,originRawHigh b p j := by
    intro i hi
    have hi' := ((origin_caps_iff hz).mp (he' hi)).1
    have hi'' := rise_cut_large h.base (fun h=>hn (prime_iff.mp h)) hi'
    exact hh.both hi (hm _ (Finset.erase_subset ..) (Finset.card_erase_lt_of_mem hi)) rfl
      (h.origin_raw_cell hi'.1 hi'' b) (fun _ _=>origin_raw_pos ..)
  have h₁ : OriginPrivateLoss p z b d k e :=
    fun i hi=>lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_left _ ht)) (hu i hi).1
  have h₂ : OriginSharedGain p z b d k e := fun i hi=>(hu i hi).2
  have h₃ := h₂.width h.pair.left hz hd he' hh.member
  exact ⟨e,he,h₁.trace h.pair.left hz hd he' h₃,h₂,fun _ hi=>h₂.rise h.pair.left hz hd he' hi⟩

end A211384Rounding
#print axioms A211384Rounding.Peak.origin_reverse_pick
