import A211384Track22FiniteReturnOctaveSort

/-!
# Counting distinct odd divisors in the lower dyadic bands
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem return_octave_count {S : Finset Nat}
    (hp : ∀ r∈S, Nat.Prime r ∧ ¬2∣r ∧ r∣z)
    (ho : ¬ReturnOctave z (2^(k+1)) b) :
    ((S ×ˢ S).filter (fun x => x.1 ≠ x.2 ∧ Nat.log 2 (x.1*x.2)=k)).card≤2*b := by
  let F := (S ×ˢ S).filter (fun x => x.1 ≠ x.2 ∧ Nat.log 2 (x.1*x.2)=k)
  have hh (p : Nat × Nat) (h : p∈F) : p.1∈S ∧ p.2∈S := by
    exact Finset.mem_product.mp (Finset.mem_filter.mp h).1
  refine Nat.le_trans (return_octave_fiber (F:=F) (fun p h =>
    ⟨(hp _ (hh p h).1).1,(hp _ (hh p h).2).1⟩)) (Nat.mul_le_mul_left _ ?_)
  by_contra! hc
  apply ho
  apply return_octave_sort hc
  intro r hr
  obtain ⟨p,h,rfl⟩ := Finset.mem_image.mp hr
  obtain ⟨h₁,o₁,d₁⟩ := hp _ (hh p h).1
  obtain ⟨h₂,o₂,d₂⟩ := hp _ (hh p h).2
  obtain ⟨_,hn,hl⟩ := Finset.mem_filter.mp h
  have hcp := h₁.coprime_iff_not_dvd.mpr (fun hd => hn ((Nat.prime_dvd_prime_iff_eq h₁ h₂).mp hd))
  refine ⟨Nat.lt_of_lt_of_le h₁.one_lt (Nat.le_mul_of_pos_right _ h₂.pos),
    fun hd=>?_,hcp.mul_dvd_of_dvd_of_dvd d₁ d₂,hl⟩
  exact (Nat.prime_two.dvd_mul.mp hd).elim o₁ o₂

theorem return_octave_below {S : Finset Nat}
    (hp : ∀ r∈S, Nat.Prime r ∧ ¬2∣r ∧ r∣z)
    (ho : ∀ k<u, ¬ReturnOctave z (2^(k+1)) b) :
    ((S ×ˢ S).filter (fun x => Nat.log 2 (x.1*x.2)<u)).card≤S.card+u*(2*b) := by
  let F := fun k => (S ×ˢ S).filter (fun x => x.1 ≠ x.2 ∧ Nat.log 2 (x.1*x.2)=k)
  apply Nat.le_trans (Finset.card_le_card
    (t:=S.image (fun r=>(r,r)) ∪ (Finset.range u).biUnion F) ?_)
  · refine Nat.le_trans (Finset.card_union_le ..) (Nat.add_le_add Finset.card_image_le
      (Nat.le_trans Finset.card_biUnion_le ?_))
    have h := Finset.sum_le_sum (s:=Finset.range u) (fun k hk =>
      return_octave_count hp (ho k (Finset.mem_range.mp hk)))
    simpa using h
  rintro ⟨r,s⟩ h
  obtain ⟨hs,hl⟩ := Finset.mem_filter.mp h
  by_cases he : r=s
  · subst s
    exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨_,(Finset.mem_product.mp hs).1,rfl⟩)
  exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨_,Finset.mem_range.mpr hl,
    Finset.mem_filter.mpr ⟨hs,he,rfl⟩⟩)

end A211384Rounding
#print axioms A211384Rounding.return_octave_count
#print axioms A211384Rounding.return_octave_below
