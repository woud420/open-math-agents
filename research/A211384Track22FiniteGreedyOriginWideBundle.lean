import A211384Track22FiniteGreedyOriginWidePacketProduct

/-!
# Grouping every prime up through one third of the repeated prime
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

variable {S : Finset Nat}

theorem origin_bundle (hp : 3≤p) (hs : ∀ r∈S,3*r≤p ∧ r^2≤p/3)
    (hh : p/3<(∏ r∈S,r)^2) :
    ∃ T⊆S,p/3<(∏ r∈T,r)^2 ∧ 3*(∏ r∈T,r)≤p := by
  let L := S.powerset.filter (fun T=>p/3<(∏ r∈T,r)^2)
  have h₁ : S∈L := Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.Subset.refl _),hh⟩
  obtain ⟨T,hT,hmin⟩ := Finset.exists_min_image L Finset.card ⟨S,h₁⟩
  obtain ⟨ht,h₂⟩ := Finset.mem_filter.mp hT
  have h₃ := Finset.mem_powerset.mp ht
  refine ⟨T,h₃,h₂,?_⟩
  have ht' : T.Nonempty := by
    by_contra! h
    rw [h,Finset.prod_empty,one_pow] at h₂
    exact Nat.not_lt_of_ge (show 1≤p/3 by omega) h₂
  obtain ⟨r,hr⟩ := ht'
  have hv : (∏ s∈T.erase r,s)^2≤p/3 := by
    by_contra! h
    have h₄ : T.erase r∈L := Finset.mem_filter.mpr
      ⟨Finset.mem_powerset.mpr ((Finset.erase_subset _ _).trans h₃),h⟩
    exact Nat.not_lt_of_ge (hmin _ h₄) (Finset.card_erase_lt_of_mem hr)

  rw [←Finset.mul_prod_erase T (fun i=>i) hr,Nat.mul_comm 3]
  apply (Nat.le_div_iff_mul_le (by decide : 0<3)).mp
  apply (Nat.pow_le_pow_iff_left (by decide : 2≠0)).mp
  rw [Nat.mul_pow,sq (p/3)]
  exact Nat.mul_le_mul (hs _ (h₃ hr)).2 hv

theorem origin_bundle_gap (hp : 3≤p) (hs : ∀ r∈S,3*r≤p)
    (hh : p/3<(∏ r∈S,r)^2) :
    ∃ T⊆S,p/3<(∏ r∈T,r)^2 ∧ 3*(∏ r∈T,r)≤p := by
  by_cases hv : ∀ r∈S,r^2≤p/3
  · exact origin_bundle hp (fun r h=>⟨hs _ h,hv _ h⟩) hh
  push Not at hv
  obtain ⟨r,hr,hl⟩ := hv
  refine ⟨{r},Finset.singleton_subset_iff.mpr hr,?_⟩
  rw [Finset.prod_singleton]
  exact ⟨hl,hs _ hr⟩

theorem origin_bundle_one (hp : 3≤p) (hh : p/3<r^2) : 1<r := by
  by_contra! h
  exact Nat.not_lt_of_ge (le_trans (Nat.pow_le_pow_left h 2)
    (show 1^2≤p/3 by omega)) hh

end A211384Rounding
#print axioms A211384Rounding.origin_bundle
#print axioms A211384Rounding.origin_bundle_gap
#print axioms A211384Rounding.origin_bundle_one
