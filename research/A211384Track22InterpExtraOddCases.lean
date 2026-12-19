import A211384Track22InterpExtraMedium

/-!
# The remaining small placements at primes at least seven
-/
namespace A211384Rounding

variable {r s : Nat}

theorem interp_extra_prime_options (hs : IsPrime s) (hl : 7<s) (hu : s<85) :
    s=11 ∨ s=13 ∨ s=17 ∨ s=19 ∨ s=23 ∨ s=29 ∨ s=31 ∨ s=37 ∨ s=41 ∨ s=43 ∨
    s=47 ∨ s=53 ∨ s=59 ∨ s=61 ∨ s=67 ∨ s=71 ∨ s=73 ∨ s=79 ∨ s=83 := by
  have ho := odd_prime_not_even hs (by omega)
  have ht : ¬3∣s := by intro hh;have := hs.factors 3 hh;omega
  have hv : ¬5∣s := by intro hh;have := hs.factors 5 hh;omega
  have hh : ¬7∣s := by intro he;have := hs.factors 7 he;omega
  have he : ∀ i : Fin 85, 7<i.val → ¬2∣i.val → ¬3∣i.val → ¬5∣i.val → ¬7∣i.val →
      i.val=11 ∨ i.val=13 ∨ i.val=17 ∨ i.val=19 ∨ i.val=23 ∨ i.val=29 ∨ i.val=31 ∨
      i.val=37 ∨ i.val=41 ∨ i.val=43 ∨ i.val=47 ∨ i.val=53 ∨ i.val=59 ∨ i.val=61 ∨
      i.val=67 ∨ i.val=71 ∨ i.val=73 ∨ i.val=79 ∨ i.val=83 := by decide
  exact he ⟨s,hu⟩ hl ho ht hv hh

theorem interp_extra_thirteen (hs : IsPrime s) (hl : 13<s) :
    ExtraStraight 13 s ∨ ExtraFold 13 s := by
  by_cases hh : 85≤s
  · exact .inl (interp_extra_medium (u:=5) (v:=4) (by decide) (by decide)
      (by decide) (by decide) (by omega) (by simp;omega) (by simp;omega))
  rcases interp_extra_prime_options hs (by omega) (by omega) with
    h|h|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · omega
  · omega
  · exact .inr ⟨17,10,1,9,9,by decide⟩
  · exact .inr ⟨19,9,1,10,11,by decide⟩
  · exact .inl ⟨6,4,by decide,by decide,⟨3,4,37,by decide⟩,⟨2,3,49,by decide⟩⟩
  · exact .inr ⟨16,11,2,8,15,by decide⟩
  · exact .inr ⟨16,11,2,8,17,by decide⟩
  · exact .inr ⟨19,9,2,10,19,by decide⟩
  · exact .inr ⟨16,11,3,8,21,by decide⟩
  · exact .inr ⟨15,12,3,8,23,by decide⟩
  · exact .inr ⟨16,11,3,8,25,by decide⟩
  · exact .inr ⟨18,10,3,9,27,by decide⟩
  · exact .inr ⟨16,11,4,8,31,by decide⟩
  · exact .inr ⟨16,11,4,8,31,by decide⟩
  · exact .inr ⟨17,10,5,9,34,by decide⟩
  · exact .inr ⟨15,12,5,8,37,by decide⟩
  · exact .inr ⟨15,12,5,8,37,by decide⟩
  · exact .inr ⟨16,11,5,8,41,by decide⟩
  exact .inr ⟨16,11,6,8,43,by decide⟩

end A211384Rounding
#print axioms A211384Rounding.interp_extra_prime_options
#print axioms A211384Rounding.interp_extra_thirteen
