import A211384Track22FiniteSpanSmall

/-!
# The close supports starting with seven, apart from the three smallest
-/
namespace A211384Rounding

variable {p q r s t x y n d f k m u v w : Nat}

local macro "span_check" : tactic =>
  `(tactic| (set_option synthInstance.maxSize 1024 in
            constructor
            · simp -failIfUnchanged only [SpanLayout,SpanTiles,SpanBox,if_true,if_false,show (1:Nat)≠0 by decide,
                show (2:Nat)≠0 by decide,show (2:Nat)≠1 by decide]; decide
            · unfold SpanReturn SpanSection; decide))

set_option maxHeartbeats 20000000 in
theorem span_seven_plan (hr : IsPrime r) (hs : IsPrime s) (ht : IsPrime t)
    (hi : 7<r) (hj : r<s) (hk : s<t) (hl : t<42) (hf : r≠11 ∨ s≠13 ∨ 23<t) :
    SpanPlan 7 r s t := by
  have ha := span_small_prime hr (by omega) (by omega)
  have hb := span_small_prime hs (by omega) (by omega)
  have hc := span_small_prime ht (by omega) (by omega)
  rcases (by omega : r=11 ∨ r=13 ∨ r=17 ∨ r=19 ∨ r=23 ∨ r=29 ∨ r=31) with
     rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · rcases (by omega : s=13 ∨ s=17 ∨ s=19 ∨ s=23 ∨ s=29 ∨ s=31 ∨ s=37) with
       rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · rcases (by omega : t=29 ∨ t=31 ∨ t=37 ∨ t=41) with
         rfl|rfl|rfl|rfl
      · exact ⟨2,334,264,13,3,10,9,by span_check⟩
      · exact ⟨2,334,283,14,3,10,9,by span_check⟩
      · exact ⟨2,334,337,16,3,10,9,by span_check⟩
      · exact ⟨2,334,374,18,3,10,9,by span_check⟩
    · rcases (by omega : t=19 ∨ t=23 ∨ t=29 ∨ t=31 ∨ t=37 ∨ t=41) with
         rfl|rfl|rfl|rfl|rfl|rfl
      · exact ⟨0,293,262,8,5,14,5,by span_check⟩
      · exact ⟨0,355,262,8,5,17,5,by span_check⟩
      · exact ⟨0,447,262,8,5,21,5,by span_check⟩
      · exact ⟨0,478,262,8,5,23,5,by span_check⟩
      · exact ⟨0,570,262,8,5,27,5,by span_check⟩
      · exact ⟨0,632,262,8,5,30,5,by span_check⟩
    · rcases (by omega : t=23 ∨ t=29 ∨ t=31 ∨ t=37 ∨ t=41) with
         rfl|rfl|rfl|rfl|rfl
      · exact ⟨0,355,293,9,5,17,5,by span_check⟩
      · exact ⟨0,447,293,9,5,21,5,by span_check⟩
      · exact ⟨0,478,293,9,5,23,5,by span_check⟩
      · exact ⟨0,570,293,9,5,27,5,by span_check⟩
      · exact ⟨0,632,293,9,5,30,5,by span_check⟩
    · rcases (by omega : t=29 ∨ t=31 ∨ t=37 ∨ t=41) with
         rfl|rfl|rfl|rfl
      · exact ⟨2,591,249,13,3,19,9,by span_check⟩
      · exact ⟨2,591,266,14,3,19,9,by span_check⟩
      · exact ⟨0,570,355,11,5,27,5,by span_check⟩
      · exact ⟨0,632,355,11,5,30,5,by span_check⟩
    · rcases (by omega : t=31 ∨ t=37 ∨ t=41) with
         rfl|rfl|rfl
      · exact ⟨2,745,266,14,3,24,9,by span_check⟩
      · exact ⟨2,745,317,16,3,24,9,by span_check⟩
      · exact ⟨0,632,447,14,5,30,5,by span_check⟩
    · rcases (by omega : t=37 ∨ t=41) with
         rfl|rfl
      · exact ⟨2,796,322,16,3,25,9,by span_check⟩
      · exact ⟨2,796,356,18,3,25,9,by span_check⟩
    · obtain rfl := (by omega : t=41)
      exact ⟨2,950,354,18,3,30,9,by span_check⟩
  · rcases (by omega : s=17 ∨ s=19 ∨ s=23 ∨ s=29 ∨ s=31 ∨ s=37) with
       rfl|rfl|rfl|rfl|rfl|rfl
    · rcases (by omega : t=19 ∨ t=23 ∨ t=29 ∨ t=31 ∨ t=37 ∨ t=41) with
         rfl|rfl|rfl|rfl|rfl|rfl
      · exact ⟨0,323,310,7,6,14,5,by span_check⟩
      · exact ⟨1,258,419,11,6,13,5,by span_check⟩
      · exact ⟨0,493,310,7,6,21,5,by span_check⟩
      · exact ⟨0,527,310,7,6,23,5,by span_check⟩
      · exact ⟨0,629,310,7,6,27,5,by span_check⟩
      · exact ⟨0,697,310,7,6,30,5,by span_check⟩
    · rcases (by omega : t=23 ∨ t=29 ∨ t=31 ∨ t=37 ∨ t=41) with
         rfl|rfl|rfl|rfl|rfl
      · exact ⟨1,289,419,11,6,14,5,by span_check⟩
      · exact ⟨0,440,346,9,6,21,5,by span_check⟩
      · exact ⟨0,471,346,9,6,23,5,by span_check⟩
      · exact ⟨0,562,346,9,6,27,5,by span_check⟩
      · exact ⟨0,622,346,9,6,30,5,by span_check⟩
    · rcases (by omega : t=29 ∨ t=31 ∨ t=37 ∨ t=41) with
         rfl|rfl|rfl|rfl
      · exact ⟨1,360,528,13,6,17,5,by span_check⟩
      · exact ⟨1,349,565,15,6,17,5,by span_check⟩
      · exact ⟨0,562,419,11,6,27,5,by span_check⟩
      · exact ⟨0,622,419,11,6,30,5,by span_check⟩
    · rcases (by omega : t=31 ∨ t=37 ∨ t=41) with
         rfl|rfl|rfl
      · exact ⟨2,880,283,14,3,23,10,by span_check⟩
      · exact ⟨1,442,674,17,6,21,5,by span_check⟩
      · exact ⟨0,641,528,13,6,30,5,by span_check⟩
    · rcases (by omega : t=37 ∨ t=41) with
         rfl|rfl
      · exact ⟨1,473,674,17,6,23,5,by span_check⟩
      · exact ⟨1,471,747,19,6,23,5,by span_check⟩
    · obtain rfl := (by omega : t=41)
      exact ⟨2,1123,374,18,3,29,10,by span_check⟩
  · rcases (by omega : s=19 ∨ s=23 ∨ s=29 ∨ s=31 ∨ s=37) with
       rfl|rfl|rfl|rfl|rfl
    · rcases (by omega : t=23 ∨ t=29 ∨ t=31 ∨ t=37 ∨ t=41) with
         rfl|rfl|rfl|rfl|rfl
      · exact ⟨0,343,453,9,8,17,5,by span_check⟩
      · exact ⟨0,432,453,9,8,21,5,by span_check⟩
      · exact ⟨0,462,453,9,8,23,5,by span_check⟩
      · exact ⟨0,551,453,9,8,27,5,by span_check⟩
      · exact ⟨0,610,453,9,8,30,5,by span_check⟩
    · rcases (by omega : t=29 ∨ t=31 ∨ t=37 ∨ t=41) with
         rfl|rfl|rfl|rfl
      · exact ⟨0,432,548,11,8,21,5,by span_check⟩
      · exact ⟨0,462,548,11,8,23,5,by span_check⟩
      · exact ⟨0,551,548,11,8,27,5,by span_check⟩
      · exact ⟨0,610,548,11,8,30,5,by span_check⟩
    · rcases (by omega : t=31 ∨ t=37 ∨ t=41) with
         rfl|rfl|rfl
      · exact ⟨0,485,691,13,8,23,5,by span_check⟩
      · exact ⟨0,578,691,13,8,27,5,by span_check⟩
      · exact ⟨0,641,691,13,8,30,5,by span_check⟩
    · rcases (by omega : t=37 ∨ t=41) with
         rfl|rfl
      · exact ⟨0,551,738,15,8,27,5,by span_check⟩
      · exact ⟨0,610,738,15,8,30,5,by span_check⟩
    · obtain rfl := (by omega : t=41)
      exact ⟨0,625,881,17,8,30,5,by span_check⟩
  · rcases (by omega : s=23 ∨ s=29 ∨ s=31 ∨ s=37) with
       rfl|rfl|rfl|rfl
    · rcases (by omega : t=29 ∨ t=31 ∨ t=37 ∨ t=41) with
         rfl|rfl|rfl|rfl
      · exact ⟨0,429,612,11,9,21,5,by span_check⟩
      · exact ⟨0,459,612,11,9,23,5,by span_check⟩
      · exact ⟨0,547,612,11,9,27,5,by span_check⟩
      · exact ⟨0,606,612,11,9,30,5,by span_check⟩
    · rcases (by omega : t=31 ∨ t=37 ∨ t=41) with
         rfl|rfl|rfl
      · exact ⟨0,459,772,14,9,23,5,by span_check⟩
      · exact ⟨0,547,772,14,9,27,5,by span_check⟩
      · exact ⟨0,606,772,14,9,30,5,by span_check⟩
    · rcases (by omega : t=37 ∨ t=41) with
         rfl|rfl
      · exact ⟨0,547,825,15,9,27,5,by span_check⟩
      · exact ⟨0,606,825,15,9,30,5,by span_check⟩
    · obtain rfl := (by omega : t=41)
      exact ⟨0,606,985,18,9,30,5,by span_check⟩
  · rcases (by omega : s=29 ∨ s=31 ∨ s=37) with
       rfl|rfl|rfl
    · rcases (by omega : t=31 ∨ t=37 ∨ t=41) with
         rfl|rfl|rfl
      · exact ⟨0,454,934,14,11,23,5,by span_check⟩
      · exact ⟨0,542,934,14,11,27,5,by span_check⟩
      · exact ⟨0,601,934,14,11,30,5,by span_check⟩
    · rcases (by omega : t=37 ∨ t=41) with
         rfl|rfl
      · exact ⟨0,542,999,15,11,27,5,by span_check⟩
      · exact ⟨0,601,999,15,11,30,5,by span_check⟩
    · obtain rfl := (by omega : t=41)
      exact ⟨0,601,1192,18,11,30,5,by span_check⟩
  · rcases (by omega : s=31 ∨ s=37) with
       rfl|rfl
    · rcases (by omega : t=37 ∨ t=41) with
         rfl|rfl
      · exact ⟨0,537,1259,15,14,27,5,by span_check⟩
      · exact ⟨0,595,1259,15,14,30,5,by span_check⟩
    · obtain rfl := (by omega : t=41)
      exact ⟨0,625,1503,17,14,30,5,by span_check⟩
  · obtain rfl := (by omega : s=37)
    obtain rfl := (by omega : t=41)
    exact ⟨0,594,1606,18,15,30,5,by span_check⟩

end A211384Rounding
#print axioms A211384Rounding.span_seven_plan
