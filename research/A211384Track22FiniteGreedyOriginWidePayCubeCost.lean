import A211384Track22FiniteGreedyOriginWidePayCubeBuild

/-!
# Binomial antichains, exponential size, and divisibility of the multiplier excess
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

variable {K S T : Finset Nat} {f : Finset Nat→Nat}

theorem OriginCubeMap.order (o : OriginCubeMap K n z x u f)
    (hs : S∈originPayCube K) (ht : T∈originPayCube K) (hd : f S∣f T) : S⊆T :=
  o.detect _ hs _ (origin_pay_cube_iff.mp ht).1.1 (Nat.dvd_trans hd (o.support _ ht))

theorem OriginCubeMap.inj (o : OriginCubeMap K n z x u f) : Set.InjOn f ↑(originPayCube K) :=
  fun _ hs _ ht h=>Finset.Subset.antisymm (o.order hs ht (dvd_of_eq h))
    (o.order ht hs (dvd_of_eq h.symm))

theorem OriginCubeMap.total (o : OriginCubeMap K n z x u f)
    (hu : v<u) (hz : 0<z) : 2^K.card-2≤(originPaySet n z v x).card := by
  rw [←origin_pay_cube_card]
  apply Finset.card_le_card_of_injOn f _ o.inj
  intro S hs
  obtain ⟨hl,hd,he⟩ := o.proper _ hs
  have h₁ := o.tall _ hs
  exact Finset.mem_filter.mpr ⟨Nat.mem_properDivisors.mpr ⟨hd,hl⟩,h₁,he,
    lt_of_lt_of_le hu (Nat.le_of_dvd (mul_pos_of_step (le_trans hz h₁)) (o.high _ hs))⟩

theorem OriginCubeMap.level (o : OriginCubeMap K n z x u f)
    (hi : 0< i) (hj : i<K.card) (hm : m<K.card.choose i) :
    OriginHeightCommon n x z m u := by
  have hs : K.powersetCard i⊆originPayCube K := by
    intro S h
    obtain ⟨h,h₁⟩ := Finset.mem_powersetCard.mp h
    exact origin_pay_cube_iff.mpr ⟨⟨h,fun he=>Nat.not_le_of_gt (by omega : S.card<K.card)
      (Finset.card_le_card he)⟩,by omega⟩
  refine ⟨(K.powersetCard i).image f,?_,?_,?_⟩
  · rw [Finset.card_image_of_injOn (o.inj.mono (show ↑(K.powersetCard i)⊆↑(originPayCube K)
      from hs)),Finset.card_powersetCard]
    exact hm
  · intro d hd
    obtain ⟨S,hS,rfl⟩ := Finset.mem_image.mp hd
    obtain ⟨hl,hd,he⟩ := o.proper _ (hs hS)
    exact ⟨o.tall _ (hs hS),hl,hd,he,o.high _ (hs hS)⟩
  intro d hd e he hh
  obtain ⟨S,hS,rfl⟩ := Finset.mem_image.mp hd
  obtain ⟨T,hT,rfl⟩ := Finset.mem_image.mp he
  apply congrArg f
  exact Finset.eq_of_subset_of_card_le (o.order (hs hS) (hs hT) hh)
    (by rw [(Finset.mem_powersetCard.mp hS).2,(Finset.mem_powersetCard.mp hT).2])

end A211384Rounding
#print axioms A211384Rounding.OriginCubeMap.order
#print axioms A211384Rounding.OriginCubeMap.inj
#print axioms A211384Rounding.OriginCubeMap.total
#print axioms A211384Rounding.OriginCubeMap.level
