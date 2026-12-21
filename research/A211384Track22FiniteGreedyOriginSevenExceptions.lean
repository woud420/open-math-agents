import A211384Track22FiniteGreedyOriginSevenPrimeFit

/-!
# The four shorter exceptional arithmetic packings
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem origin_pack_a (hr : r=11 ∨ r=13) (hv : 29≤v) (hw : 31≤w) :
    OriginPackSeven r 17 19 23 v w := by
  right;right;left
  have h₁ := origin_pack_first (by decide : 7<17) (by decide : 17<23)
    (by decide) (by decide) (by decide)
  rcases hr with rfl|rfl
  · refine ⟨h₁,⟨15,9,by decide,by decide,by decide,by decide,by decide,by decide,by decide,
      by decide,by decide⟩,8,5,23,3,by decide,by decide,by decide,by decide,by decide,
      by decide,by decide,by decide,by decide,by decide,by decide,?_,by decide,?_,by decide,?_,?_⟩
    all_goals omega
  refine ⟨h₁,⟨13,9,by decide,by decide,by decide,by decide,by decide,by decide,by decide,
    by decide,by decide⟩,8,5,27,3,by decide,by decide,by decide,by decide,by decide,
    by decide,by decide,by decide,by decide,by decide,by decide,?_,by decide,?_,by decide,?_,?_⟩
  all_goals omega

theorem origin_pack_b (hv : 53≤v) (hw : 59≤w) :
    OriginPackSeven 17 19 43 47 v w := by
  right;right;left
  refine ⟨origin_pack_first (by decide) (by decide) (by decide) (by decide) (by decide),
    ⟨20,9,by decide,by decide,by decide,by decide,by decide,by decide,by decide,
    by decide,by decide⟩,17,6,39,3,by decide,by decide,by decide,by decide,by decide,
    by decide,by decide,by decide,by decide,by decide,by decide,?_,by decide,?_,by decide,?_,?_⟩
  all_goals omega

theorem origin_pack_c (hv : 53≤v) (hw : 59≤w) :
    OriginPackSeven 37 41 43 47 v w := by
  right;right;right
  refine ⟨origin_pack_first (by decide) (by decide) (by decide) (by decide) (by decide),
    origin_pack_second (by decide) (by decide) (by decide),
    7,6,47,6,by decide,by decide,by decide,by decide,by decide,
    by decide,by decide,by decide,by decide,by decide,by decide,?_,by decide,?_,by decide,?_,?_⟩
  all_goals omega

end A211384Rounding
#print axioms A211384Rounding.origin_pack_a
#print axioms A211384Rounding.origin_pack_b
#print axioms A211384Rounding.origin_pack_c
