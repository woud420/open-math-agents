import A211384Track22GridLane

/-!
# The small odd primes in three shifted intervals
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

def LaneException (r s t : Nat) :=
  (r=3 ∧ (s=5 ∨ (s=7 ∧ t≤13) ∨ (s=11 ∧ t≤19) ∨
    (s=13 ∧ (t=17 ∨ t=23)) ∨ (s=17 ∧ t=29))) ∨ (r=7 ∧ s=11 ∧ t=13)

theorem lane_small_prime (ht : IsPrime t) (he : 3<t) :
    t=5 ∨ t=7 ∨ t=11 ∨ t=13 ∨ t=17 ∨ t=19 ∨ t=23 ∨ t=29 ∨ 31≤t := by
  have ho := odd_prime_not_even ht (by omega)
  have h₃ : ¬3∣t := fun hd=>by have := ht.factors _ hd;omega
  have h₅ : t≠25 := by intro hh;subst t;have := ht.factors 5 (by decide);omega
  omega

theorem lanes_three (hs : IsPrime s) (ht : IsPrime t) (hi : 3<s) (hj : s<t)
    (he : ¬ LaneException 3 s t) : Lanes 3 s t := by
  by_cases hv : 18≤s
  · exact .inl ⟨3,1,by unfold Lane;omega⟩
  unfold LaneException at he
  have h₁ := odd_prime_not_even hs (by omega)
  have h₂ := odd_prime_not_even ht (by omega)
  have h₃ : t≠33 := by intro hl;subst t;have := ht.factors 3 (by decide);omega
  by_cases hw : 2*s≤t
  · exact .inl ⟨1,1,by unfold Lane;omega⟩
  have hp := lane_small_prime hs hi
  have hq := lane_small_prime ht (by omega)
  rcases (by omega : s=13 ∧ t=19 ∨ s=17 ∧ (t=19 ∨ t=23 ∨ t=31)) with ⟨rfl,rfl⟩|⟨rfl,h⟩
  · exact .inr (.inr (.inl ⟨3,1,by unfold Lane;decide⟩))
  by_cases hl : t=31
  · subst t;exact .inr (.inr (.inl ⟨5,1,by unfold Lane;decide⟩))
  exact .inr (.inr (.inl ⟨3,1,by unfold Lane;omega⟩))

theorem lanes_five (hs : IsPrime s) (ht : IsPrime t) (hi : 5<s) (hj : s<t) :
    Lanes 5 s t := by
  by_cases hv : 30≤s
  · exact .inl ⟨3,1,by unfold Lane;omega⟩
  have hq := lane_small_prime ht (by omega)
  have hp := lane_small_prime hs (by omega)
  rcases (by omega : s=7 ∨ s=11 ∨ s=13 ∨ s=17 ∨ s=19 ∨ s=23 ∨ s=29) with
    rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact .inr (.inl ⟨1,3,by unfold Lane;omega⟩)
  · exact .inr (.inl ⟨1,5,by unfold Lane;omega⟩)
  · by_cases hl : 26≤t
    · exact .inl ⟨1,1,by unfold Lane;omega⟩
    rcases (by omega : t=17 ∨ t=19 ∨ t=23) with rfl|rfl|rfl
    · exact .inr (.inr (.inr (.inl ⟨1,7,by unfold Lane;decide⟩)))
    · exact .inr (.inr (.inr (.inl ⟨1,9,by unfold Lane;decide⟩)))
    exact .inr (.inr (.inr (.inl ⟨1,11,by unfold Lane;decide⟩)))
  · exact .inr (.inl ⟨1,7,by unfold Lane;omega⟩)
  · exact .inr (.inl ⟨1,9,by unfold Lane;omega⟩)
  · exact .inr (.inl ⟨1,11,by unfold Lane;omega⟩)
  exact .inr (.inl ⟨1,13,by unfold Lane;omega⟩)

end A211384Rounding
#print axioms A211384Rounding.lane_small_prime
#print axioms A211384Rounding.lanes_three
#print axioms A211384Rounding.lanes_five
