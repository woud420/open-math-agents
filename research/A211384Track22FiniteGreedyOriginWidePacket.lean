import A211384Track22FiniteGreedyOriginWideOuterDescent

/-!
# A minimal product crossing the cubic threshold
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

variable {S : Finset Nat}

theorem origin_packet (hp : 0<p) (hs : ∀ r∈S,(3*r)^3≤p)
    (hh : p*p<(∏ r∈S,r)^3) :
    ∃ T⊆S,p*p<(∏ r∈T,r)^3 ∧ 3*(∏ r∈T,r)≤p := by
  let L := S.powerset.filter (fun T=>p*p<(∏ r∈T,r)^3)
  have h₁ : S∈L := Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.Subset.refl _),hh⟩
  obtain ⟨T,hT,hmin⟩ := Finset.exists_min_image L Finset.card ⟨S,h₁⟩
  obtain ⟨ht,h₂⟩ := Finset.mem_filter.mp hT
  have h₃ := Finset.mem_powerset.mp ht
  refine ⟨T,h₃,h₂,?_⟩
  have ht' : T.Nonempty := by
    by_contra! h
    rw [h,Finset.prod_empty,one_pow] at h₂
    exact Nat.not_lt_of_ge (Nat.mul_pos hp hp) h₂
  obtain ⟨r,hr⟩ := ht'
  have hv : (∏ s∈T.erase r,s)^3≤p*p := by
    by_contra! h
    have h₄ : T.erase r∈L := Finset.mem_filter.mpr
      ⟨Finset.mem_powerset.mpr ((Finset.erase_subset _ _).trans h₃),h⟩
    exact Nat.not_lt_of_ge (hmin _ h₄) (Finset.card_erase_lt_of_mem hr)
  rw [←Finset.mul_prod_erase T (fun i=>i) hr,←Nat.mul_assoc]
  by_contra! h
  apply Nat.not_le_of_gt (Nat.pow_lt_pow_left h (by decide : 3≠0))
  rw [Nat.mul_pow]
  exact le_trans (Nat.mul_le_mul (hs _ (h₃ hr)) hv) (le_of_eq (by ring))

end A211384Rounding
#print axioms A211384Rounding.origin_packet
