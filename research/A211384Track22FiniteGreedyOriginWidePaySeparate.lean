import A211384Track22FiniteGreedyOriginWidePaySites

/-!
# A tall source cannot serve subproducts missing its required directions
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

variable {K S T U : Finset Nat}

theorem OriginFace.separate (o : OriginFace n x c K) (hs : S⊆K) (hu : U⊆K)
    (hr : r∈S) (hd : d∣originFaceIndex x S) (he : ¬d∣originFaceIndex x (S.erase r))
    (hv : d∣originFaceIndex x U) : r∈U := by
  by_contra hr'
  have h₁ : Nat.Coprime r (∏ i∈U,i) :=
    Nat.Coprime.prod_right (fun i hi=>o.coprime _ (hs hr) _ (hu hi) (by rintro rfl;contradiction))
  rw [←origin_face_index_join _ hr] at hd
  have h₂ : d∣(∏ i∈U,i)*originFaceIndex x (S.erase r) := by
    apply Nat.dvd_trans hv
    exact Nat.mul_dvd_mul_left _ (Nat.dvd_mul_left ..)
  have h₃ := Nat.dvd_gcd hd h₂
  rw [Nat.gcd_mul_right,h₁.gcd_eq_one,Nat.one_mul] at h₃
  exact he h₃

theorem origin_pay_fiber {L : Finset (Finset Nat)} (hL : ∀ U∈L,U⊆K ∧ U.card=i ∧ T⊆U)
    (hs : T⊆K) (hc : T.card=m) : L.card≤(K.card-m).choose (i-m) := by
  rw [←hc,←Finset.card_sdiff_of_subset hs,←Finset.card_powersetCard]
  apply Finset.card_le_card_of_injOn (fun U=>U \ T)
  · intro U hU
    obtain ⟨hu,hi,ht⟩ := hL _ hU
    apply Finset.mem_powersetCard.mpr
    refine ⟨?_,by rw [Finset.card_sdiff_of_subset ht,hi]⟩
    intro u h
    obtain ⟨h,he⟩ := Finset.mem_sdiff.mp h
    exact Finset.mem_sdiff.mpr ⟨hu h,he⟩
  intro U hU V hV he
  have he' := congrArg (fun S=>S∪T) he
  change U \ T ∪ T=V \ T ∪ T at he'
  rwa [Finset.sdiff_union_of_subset (hL _ hU).2.2,Finset.sdiff_union_of_subset (hL _ hV).2.2] at he'

end A211384Rounding
#print axioms A211384Rounding.OriginFace.separate
#print axioms A211384Rounding.origin_pay_fiber
