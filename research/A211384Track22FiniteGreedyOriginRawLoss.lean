import A211384Track22FiniteGreedyOriginRawSelected

/-!
# Every selected deletion has a private index with an actual multiplier drop
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

variable {l : Finset Nat}

theorem OriginRawSet.private_ratio (h : OriginRawSet p z b d k l) (hi : i∈l) :
    originWeight z d k i*(∏ j∈originPrivate (originRows p) l i,originRawHigh b p j) <
      ∏ j∈originPrivate (originRows p) l i,originRawLow b p j :=
  h.2.2.1.private_part hi (h.2.2.2 _ (Finset.erase_subset ..) (Finset.card_erase_lt_of_mem hi))

theorem OriginRawSet.drop (h : OriginRawSet p z b d k l) (hi : i∈l)
    (hc : c^(originPrivate (originRows p) l i).card≤originWeight z d k i) (hc' : 0<c) :
    ∃ u∈originPrivate (originRows p) l i,b<multiplier (p*u) ∧
      (multiplier (p*(p*u))≤b ∨ c*multiplier (p*(p*u))<multiplier (p*u)) ∧
      multiplier (p*(p*u))<multiplier (p*u) := by
  have hv := h.private_ratio hi
  have hh : ∃ u∈originPrivate (originRows p) l i,c*originRawHigh b p u<originRawLow b p u := by
    by_contra! he
    apply Nat.not_le_of_gt hv
    have hu := Finset.prod_le_prod (fun _ _=>Nat.zero_le _) he
    rw [Finset.prod_mul_distrib,Finset.prod_const] at hu
    exact le_trans hu (Nat.mul_le_mul_right _ hc)
  obtain ⟨u,hu,hh⟩ := hh
  have ht := Nat.le_mul_of_pos_left (originRawHigh b p u) hc'
  have hp : 0<originRawHigh b p u := origin_raw_pos ..
  have hg := lt_of_le_of_lt ht hh
  have hw := lt_of_le_of_lt hp hg
  have hl : b<multiplier (p*u) := by
    by_contra he
    rw [originRawLow,originRaw,if_neg he] at hw
    omega
  rw [originRawLow,originRaw,if_pos hl] at hh hg
  refine ⟨u,hu,hl,?_⟩
  by_cases hx : b<multiplier (p*(p*u))
  · rw [originRawHigh,originRaw,if_pos hx] at hh hg
    exact ⟨.inr hh,hg⟩
  exact ⟨.inl (Nat.le_of_not_lt hx),lt_of_le_of_lt (Nat.le_of_not_lt hx) hl⟩

theorem origin_raw_exclusive (hp : IsPrime p) (hz : 0<z) (hl : l⊆originCaps p z)
    (hi : i∈l) (hj : j∈l) (hne : i≠j) (hu : u∈originPrivate (originRows p) l i)
    (hv : v∈originRows p j) : ¬u∣v := by
  have hi' := ((origin_caps_iff hz).mp (hl hi)).1.1
  have hj' := ((origin_caps_iff hz).mp (hl hj)).1.1
  have hh := Finset.mem_sdiff.mp hu
  intro hd
  have h₀ := Nat.dvd_trans hd ((origin_rows_iff hj'.1).mp hv).1
  apply hh.2
  refine Finset.mem_biUnion.mpr ⟨j,Finset.mem_erase.mpr ⟨Ne.symm hne,hj⟩,(origin_rows_iff hj'.1).mpr ⟨h₀,?_⟩⟩
  have hx : ¬p∣z/u := ((origin_rows_iff hz).mp
    (origin_rows_child hz hi'.2.2 ((origin_caps_iff hz).mp (hl hi)).2 hp hh.1)).2
  intro h
  apply hx
  have h₁ := (Nat.dvd_div_iff_mul_dvd h₀).mp h
  exact (Nat.dvd_div_iff_mul_dvd (Nat.dvd_trans h₀ hj'.2.2)).mpr (Nat.dvd_trans h₁ hj'.2.2)

end A211384Rounding
#print axioms A211384Rounding.OriginRawSet.drop
#print axioms A211384Rounding.origin_raw_exclusive
