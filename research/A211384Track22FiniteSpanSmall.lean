import A211384Track22FiniteSpanPlan

/-!
# All remaining close supports starting with five
-/
namespace A211384Rounding

variable {p q r s t x y n d f k m u v w : Nat}

theorem span_small_prime (ht : IsPrime t) (he : 5<t) (hi : t<42) :
    t=7 ∨ t=11 ∨ t=13 ∨ t=17 ∨ t=19 ∨ t=23 ∨ t=29 ∨ t=31 ∨ t=37 ∨ t=41 := by
  have ho := odd_prime_not_even ht (by omega)
  have h₃ : ¬3∣t := fun hd=>by have := ht.factors _ hd;omega
  have h₅ : ¬5∣t := fun hd=>by have := ht.factors _ hd;omega
  have h₇ := lane_small_prime ht (by omega)
  have h₈ : t≠33 := by intro hh;subst t;have := ht.factors 3 (by decide);omega
  have h₉ : t≠35 := by intro hh;subst t;have := ht.factors 5 (by decide);omega
  have h₁ : t≠39 := by intro hh;subst t;have := ht.factors 3 (by decide);omega
  omega

local macro "span_check" : tactic =>
  `(tactic| (set_option synthInstance.maxSize 1024 in
            constructor
            · simp -failIfUnchanged only [SpanLayout,SpanTiles,SpanBox,if_true,if_false,show (1:Nat)≠0 by decide,
                show (2:Nat)≠0 by decide,show (2:Nat)≠1 by decide]; decide
            · unfold SpanReturn SpanSection; decide))

set_option maxHeartbeats 10000000 in
theorem span_five_plan (hr : IsPrime r) (hs : IsPrime s) (ht : IsPrime t)
    (hi : 5<r) (hj : r<s) (hk : s<t) (hl : t<35) (hf : 11≤r → t<30) :
    SpanPlan 5 r s t := by
  have ha := span_small_prime hr hi (by omega)
  have hb := span_small_prime hs (by omega) (by omega)
  have hc := span_small_prime ht (by omega) (by omega)
  rcases (by omega : r=7 ∨ r=11 ∨ r=13 ∨ r=17 ∨ r=19) with
     rfl|rfl|rfl|rfl|rfl
  · rcases (by omega : s=11 ∨ s=13 ∨ s=17 ∨ s=19 ∨ s=23 ∨ s=29) with
       rfl|rfl|rfl|rfl|rfl|rfl
    · rcases (by omega : t=13 ∨ t=17 ∨ t=19 ∨ t=23 ∨ t=29 ∨ t=31) with
         rfl|rfl|rfl|rfl|rfl|rfl
      · exact ⟨1,129,114,6,3,9,4,by span_check⟩
      · exact ⟨1,129,149,8,3,9,4,by span_check⟩
      · exact ⟨1,129,167,9,3,9,4,by span_check⟩
      · exact ⟨1,129,202,10,3,9,4,by span_check⟩
      · exact ⟨1,129,254,13,3,9,4,by span_check⟩
      · exact ⟨1,129,272,14,3,9,4,by span_check⟩
    · rcases (by omega : t=17 ∨ t=19 ∨ t=23 ∨ t=29 ∨ t=31) with
         rfl|rfl|rfl|rfl|rfl
      · exact ⟨0,199,119,6,3,13,4,by span_check⟩
      · exact ⟨0,222,116,6,3,15,4,by span_check⟩
      · exact ⟨0,269,114,6,3,19,4,by span_check⟩
      · exact ⟨0,339,115,6,3,23,4,by span_check⟩
      · exact ⟨0,362,114,6,3,25,4,by span_check⟩
    · rcases (by omega : t=19 ∨ t=23 ∨ t=29 ∨ t=31) with
         rfl|rfl|rfl|rfl
      · exact ⟨2,298,133,9,2,13,5,by span_check⟩
      · exact ⟨0,269,149,8,3,19,4,by span_check⟩
      · exact ⟨0,339,151,8,3,23,4,by span_check⟩
      · exact ⟨0,362,149,8,3,25,4,by span_check⟩
    · rcases (by omega : t=23 ∨ t=29 ∨ t=31) with
         rfl|rfl|rfl
      · exact ⟨2,333,161,11,2,14,5,by span_check⟩
      · exact ⟨0,339,168,9,3,23,4,by span_check⟩
      · exact ⟨0,362,167,9,3,25,4,by span_check⟩
    · rcases (by omega : t=29 ∨ t=31) with
         rfl|rfl
      · exact ⟨0,339,203,10,3,23,4,by span_check⟩
      · exact ⟨0,362,202,10,3,25,4,by span_check⟩
    · obtain rfl := (by omega : t=31)
      exact ⟨2,508,217,13,2,21,5,by span_check⟩
  · rcases (by omega : s=13 ∨ s=17 ∨ s=19 ∨ s=23) with
       rfl|rfl|rfl|rfl
    · rcases (by omega : t=17 ∨ t=19 ∨ t=23 ∨ t=29) with
         rfl|rfl|rfl|rfl
      · exact ⟨0,187,187,6,5,13,4,by span_check⟩
      · exact ⟨0,209,182,6,5,15,4,by span_check⟩
      · exact ⟨0,253,179,6,5,19,4,by span_check⟩
      · exact ⟨0,319,181,6,5,23,4,by span_check⟩
    · rcases (by omega : t=19 ∨ t=23 ∨ t=29) with
         rfl|rfl|rfl
      · exact ⟨0,209,237,8,5,15,4,by span_check⟩
      · exact ⟨0,253,234,8,5,19,4,by span_check⟩
      · exact ⟨0,319,236,8,5,23,4,by span_check⟩
    · rcases (by omega : t=23 ∨ t=29) with
         rfl|rfl
      · exact ⟨0,253,262,9,5,19,4,by span_check⟩
      · exact ⟨0,319,264,9,5,23,4,by span_check⟩
    · obtain rfl := (by omega : t=29)
      exact ⟨0,319,319,11,5,23,4,by span_check⟩
  · rcases (by omega : s=17 ∨ s=19 ∨ s=23) with
       rfl|rfl|rfl
    · rcases (by omega : t=19 ∨ t=23 ∨ t=29) with
         rfl|rfl|rfl
      · exact ⟨0,231,280,7,6,15,4,by span_check⟩
      · exact ⟨0,280,277,7,6,19,4,by span_check⟩
      · exact ⟨0,353,279,7,6,23,4,by span_check⟩
    · rcases (by omega : t=23 ∨ t=29) with
         rfl|rfl
      · exact ⟨0,250,309,9,6,19,4,by span_check⟩
      · exact ⟨0,315,312,9,6,23,4,by span_check⟩
    · obtain rfl := (by omega : t=29)
      exact ⟨0,315,377,11,6,23,4,by span_check⟩
  · rcases (by omega : s=19 ∨ s=23) with
       rfl|rfl
    · rcases (by omega : t=23 ∨ t=29) with
         rfl|rfl
      · exact ⟨0,245,404,9,8,19,4,by span_check⟩
      · exact ⟨0,309,408,9,8,23,4,by span_check⟩
    · obtain rfl := (by omega : t=29)
      exact ⟨0,309,493,11,8,23,4,by span_check⟩
  · obtain rfl := (by omega : s=23)
    obtain rfl := (by omega : t=29)
    exact ⟨0,307,551,11,9,23,4,by span_check⟩

end A211384Rounding
#print axioms A211384Rounding.span_small_prime
#print axioms A211384Rounding.span_five_plan
