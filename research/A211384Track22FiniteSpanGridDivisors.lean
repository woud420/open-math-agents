import A211384Track22FiniteSpanGridSmall

/-!
# Logarithmic divisor count for every small odd factor
-/
namespace A211384Rounding

variable {p q r s t x y n d f k m u v w : Nat}

variable {z B : Nat} {e : Finset Nat}

theorem Peak.span_grid_subset (h : Peak 2 q z) (hz : 27≤z)
    (hs : (test 2 q z).oneSided (a (z-1)+2))
    (hf : (test 2 q z).fits (a (z-1)+2))
    (hh : a (z-1)<2*(slots 2 q z+1))
    (hd : Q 2 z*a (z-1)<6*Q 2 (z-1)) (hq : 24*B^4≤q) (hb : 2≤B)
    (he : ∀ p∈e, Factor z p ∧ 2<p) (hv : spanRoot e≤B^2) :
    2^e.card≤21*(Nat.log 2 z+1)+1 := by
  let S := e.powerset
  have hh' : ∀ s∈S, ∀ p∈s, Factor z p := fun _ hs _ hp=>
    (he _ ((Finset.mem_powerset.mp hs) hp)).1
  have hi : Set.InjOn spanRoot S := fun _ hs _ ht hh=>
    span_root_unique (hh' _ hs) (hh' _ ht) hh
  have h₀ : S.image spanRoot⊆insert 1 (spanSmall z B) := by
    intro d hd
    obtain ⟨s,hs,rfl⟩ := Finset.mem_image.mp hd
    obtain hs' := Finset.mem_powerset.mp hs
    have h₁ := Nat.le_trans (Finset.prod_le_prod_of_subset_of_one_le' hs'
      (fun i hi _=>show 1≤ i from by have := he i hi;omega)) hv
    apply Finset.mem_insert.mpr
    by_cases hh : s=∅
    · left;simp [hh,spanRoot]
    exact .inr (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le h₁),
      span_root_le (Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hh))
        (fun p hp=>(he p (hs' hp)).2),
      span_root_odd (fun p hp=>he p (hs' hp)),span_root_dvd (hh' s hs)⟩)
  have h₁ := Nat.le_trans (Finset.card_le_card h₀) (Finset.card_insert_le ..)
  rw [Finset.card_image_of_injOn hi] at h₁
  unfold S at h₁
  rw [Finset.card_powerset] at h₁
  exact Nat.le_trans h₁ (Nat.add_le_add_right (h.span_grid_odd hz hs hf hh hd hq hb) _)

theorem Peak.span_grid_factor (h : Peak 2 q z) (hz : 27≤z)
    (hs : (test 2 q z).oneSided (a (z-1)+2))
    (hf : (test 2 q z).fits (a (z-1)+2))
    (hh : a (z-1)<2*(slots 2 q z+1))
    (hd : Q 2 z*a (z-1)<6*Q 2 (z-1)) (hq : 24*B^4≤q) (hb : 2≤B)
    (ht : 0<t) (ho : ¬2∣t) (hv : t≤B^2) (ht' : t∣z) :
    t.divisors.card≤21*(Nat.log 2 z+1)+1 := by
  have h₀ : t.divisors⊆insert 1 (spanSmall z B) := by
    intro d hd
    have h₁ := (Nat.mem_divisors.mp hd).1
    have h₂ := Nat.pos_of_dvd_of_pos h₁ ht
    have h₃ := Nat.le_of_dvd ht h₁
    apply Finset.mem_insert.mpr
    by_cases he : d=1
    · exact .inl he
    exact .inr (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),by omega,
      fun h=>ho (Nat.dvd_trans h h₁),Nat.dvd_trans h₁ ht'⟩)
  exact Nat.le_trans (Nat.le_trans (Finset.card_le_card h₀) (Finset.card_insert_le ..))
    (Nat.add_le_add_right (h.span_grid_odd hz hs hf hh hd hq hb) _)

end A211384Rounding
#print axioms A211384Rounding.Peak.span_grid_subset
#print axioms A211384Rounding.Peak.span_grid_factor
