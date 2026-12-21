import A211384Track22FiniteGreedyOriginWidePayPatternDebt

/-!
# A common antichain of multipliers with distinct supports
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

variable {K : Finset Nat} {J : Finset (Finset Nat)} {f : Finset Nat→Nat}

theorem OriginPatternMap.level (o : OriginPatternMap K n z x u J f)
    (hm : m*(K.card-1)<J.card) :
    OriginHeightCommon n x z m u := by
  have h₁ : J.image (fun S=>S.card-1)⊆Finset.range (K.card-1) := by
    intro j hj
    obtain ⟨S,hs,rfl⟩ := Finset.mem_image.mp hj
    obtain ⟨hs,h₁⟩ := origin_pay_cube_iff.mp (o.subset hs)
    have h₂ := Finset.card_lt_card hs
    exact Finset.mem_range.mpr (show S.card-1<K.card-1 by omega)
  have h₂ : ∃ j,m<(J.filter fun S=>S.card-1=j).card := by
    by_contra! h
    have h₃ := Finset.card_le_mul_card_image (f:=fun S=>S.card-1) J m (fun j _=>h j)
    have h₄ := le_trans h₃ (Nat.mul_le_mul_left _ (Finset.card_le_card h₁))
    rw [Finset.card_range] at h₄
    exact Nat.not_le_of_gt hm h₄
  obtain ⟨j,hj⟩ := h₂
  let L := J.filter fun S=>S.card-1=j
  have h₃ : L⊆J := Finset.filter_subset ..
  refine ⟨L.image f,?_,?_,?_⟩
  · rw [Finset.card_image_of_injOn (o.inj.mono (show ↑L⊆↑J from h₃))]
    exact hj
  · intro d hd
    obtain ⟨S,hS,rfl⟩ := Finset.mem_image.mp hd
    obtain ⟨hl,hd,he⟩ := o.proper _ (h₃ hS)
    exact ⟨o.tall _ (h₃ hS),hl,hd,he,o.high _ (h₃ hS)⟩
  intro d hd e he hh
  obtain ⟨S,hS,rfl⟩ := Finset.mem_image.mp hd
  obtain ⟨T,hT,rfl⟩ := Finset.mem_image.mp he
  have h₄ := (origin_pay_cube_iff.mp (o.subset (h₃ hS))).2
  have h₅ := (origin_pay_cube_iff.mp (o.subset (h₃ hT))).2
  have h₆ : S.card-1=j := (Finset.mem_filter.mp hS).2
  have h₇ : T.card-1=j := (Finset.mem_filter.mp hT).2
  apply congrArg f
  exact Finset.eq_of_subset_of_card_le (o.order (h₃ hS) (h₃ hT) hh) (by omega)

end A211384Rounding
#print axioms A211384Rounding.OriginPatternMap.level
