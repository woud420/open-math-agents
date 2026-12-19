import A211384Track22GridSmall

/-!
# A comparison for three primes with two small exceptions
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

def GridThree (r s t : Nat) :=
  ∃ w, GridPair (2*r*s) (2*r*t) w (r*s*t) ∧
    (w≤2*t ∨ GridPair w (2*s*t) (2*t) (r*s*t))

theorem grid_pair_last (hr : 7≤r) (hs : r<s) (ht : s<t) :
    GridPair (6*r) (2*s*t) (2*t) (r*s*t) := by
  refine ⟨3,s,2*t,by decide,by omega,by omega,.inl (by decide),by omega,
    Nat.le_of_eq (by ac_rfl),Nat.le_refl _,?_⟩
  rw [show 3*(s*(2*t))=6*(s*t) by rw [show 6=3*2 by decide];ac_rfl,Nat.mul_assoc r]
  exact Nat.mul_lt_mul_of_pos_right (by omega) (Nat.mul_pos (by omega) (by omega))

theorem grid_three (hr : IsPrime r) (hs : IsPrime s) (ht : IsPrime t)
    (hi : r<s) (hj : s<t) (ha : r≠2 ∨ s≠3 ∨ t≠5) (hb : r≠3 ∨ s≠5 ∨ t≠7) :
    GridThree r s t := by
  have h₁ := hr.large
  have h₂ := odd_prime_not_even hs (by omega)
  have h₃ := odd_prime_not_even ht (by omega)
  have ht3 : ¬3∣t := fun he=>by have := ht.factors 3 he;omega
  have ht9 : t≠9 := fun he=>by subst t;exact ht3 (by decide)
  have hs9 : s≠9 := fun he=>by subst s;have := hs.factors 3 (by decide);omega
  have hr4 : r≠4 := fun he=>by subst r;have := hr.factors 2 (by decide);omega
  have hr6 : r≠6 := fun he=>by subst r;have := hr.factors 2 (by decide);omega
  rcases (by omega : s=3 ∨ s=5 ∨ s=7 ∨ 11≤s) with rfl|rfl|rfl|hs'
  · have he : r=2 := by omega
    subst r
    exact ⟨12,grid_pair_three (by omega),.inl (by omega)⟩
  · have ht5 : ¬5∣t := fun he=>by have := ht.factors 5 he;omega
    obtain ⟨w,hw,hv⟩ := grid_pair_five h₁ hi (by omega) h₃ ht3 ht5 (by omega)
    exact ⟨w,hw,.inl hv⟩
  · refine ⟨5*r,grid_pair_seven h₁ (by omega) h₃,?_⟩
    by_cases hh : 5*r≤2*t
    · exact .inl hh
    have he : r=5 ∧ t=11 := by omega
    rw [he.1,he.2]
    exact .inr ⟨2,7,22,by decide⟩
  refine ⟨6*r,grid_pair_large h₁ hs' (by omega) h₃,?_⟩
  by_cases hl : 6*r≤2*t
  · exact .inl hl
  right
  by_cases hh : 7≤r
  · exact grid_pair_last hh hi hj
  have he : r=5 ∧ s=11 ∧ t=13 := by omega
  rw [he.1,he.2.1,he.2.2]
  exact ⟨2,13,22,by decide⟩

end A211384Rounding
#print axioms A211384Rounding.grid_pair_last
#print axioms A211384Rounding.grid_three
