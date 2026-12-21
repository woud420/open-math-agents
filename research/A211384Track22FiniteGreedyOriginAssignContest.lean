import A211384Track22FiniteGreedyOriginAssignTotal

/-!
# A large total needs only a single upper overlap factor
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

variable {l : Finset Nat}

def OriginAssigned (p z d k : Nat) (l : Finset Nat) :=
  l⊆originCaps p z ∧ 2≤l.card ∧
    ∀ i∈l,
      originWeight z d k i*(∏ j∈originPrivate (originRows p) l i,originRawHigh 0 p j) <
        (∏ j∈originPrivate (originRows p) l i,originAccount p z j) ∧
      originWeight z d k i*(∏ j∈originOverlap (originRows p) l i,originAccount p z j) <
        (∏ j∈originOverlap (originRows p) l i,originRawHigh 0 p j)

theorem Peak.origin_assigned (h : Peak p p z) (hn : ¬Nat.Prime z)
    (ha : a z=modulus z) (hb : a (p*z)=modulus (p*z)) (hd : 0<d)
    (hw : d^(primeRows z).card*z^k*originDebtQ p (p*z)≤slots p p z) :
    ∃ l,OriginAssigned p z d k l := by
  have hp := h.pair.left
  have hp' := Nat.zero_lt_of_lt hp.large
  have hz := Nat.zero_lt_of_lt h.base
  have ht : OriginContest (originRows p) (originAccount p z) (originRawHigh 0 p)
      (originWeight z d k) (originCaps p z) := by
    have hv : ∏ i∈originCaps p z,originWeight z d k i ≤ d^(primeRows z).card*z^k := by
      unfold originWeight
      rw [Finset.prod_mul_distrib,Finset.prod_const]
      exact Nat.mul_le_mul (Nat.pow_le_pow_right hd (Finset.card_filter_le _ _))
        (origin_cap_weight hz p k (Finset.Subset.refl _))
    have hu := le_trans (Nat.mul_le_mul_right _ hv) hw
    change _*(∏ u∈originBoard p (originCaps p z),originRawHigh 0 p u) <
      (∏ u∈originBoard p (originCaps p z),originAccount p z u)
    rw [origin_account_total hp h.base ha hb,origin_board_all hp hz,
      ←origin_raw_parallel_stem hp hz,origin_debt_stem hp (Nat.mul_pos hp' hz),←Nat.mul_assoc]
    exact lt_of_le_of_lt (Nat.mul_le_mul_right _ hu) (coface_price hp.large hp.large hz).1
  obtain ⟨e,he,hh,hm⟩ := origin_contest_min ht
  have hu : ∀ i∈e,
      originWeight z d k i*(∏ j∈originPrivate (originRows p) e i,originRawHigh 0 p j) <
        (∏ j∈originPrivate (originRows p) e i,originAccount p z j) ∧
      originWeight z d k i*(∏ j∈originOverlap (originRows p) e i,originAccount p z j) <
        (∏ j∈originOverlap (originRows p) e i,originRawHigh 0 p j) := by
    intro i hi
    have hv := hh.both hi (hm _ (Finset.erase_subset ..) (Finset.card_erase_lt_of_mem hi))
      (Nat.one_mul _).symm (h.origin_account_ratio hn (he hi)) (fun _ hj=>origin_assign_pos
        (origin_active_pos hp' (origin_active_child hp hz (he hi) hj)) _)
    rwa [Nat.one_mul] at hv
  refine ⟨e,he,?_,hu⟩
  have := Finset.card_pos.mpr hh.member
  by_contra! h₀
  obtain ⟨i,rfl⟩ := Finset.card_eq_one.mp (show e.card=1 by omega)
  have h₁ := (hu i (Finset.mem_singleton_self i)).2
  have h₂ := Nat.mul_pos hd (Nat.pow_pos (n:=k) (Nat.zero_lt_of_lt
    ((origin_caps_iff hz).mp (he (Finset.mem_singleton_self i))).1.2.large))
  simp [originOverlap] at h₁
  exact Nat.not_le_of_gt h₂ h₁.le

end A211384Rounding
#print axioms A211384Rounding.Peak.origin_assigned
