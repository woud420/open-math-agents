import A211384Track22FiniteSpanProjectColor

/-!
# Product bound in terms of maximum overlap
-/
namespace A211384Rounding

variable {p q r s t x y n d f k m u v w : Nat}

variable {i z b : Nat} {l : Finset Nat}

theorem span_project_chain (hh : ∀ i∈l,i≥b ∧ 2*i≤z)
    (ho : ∀ i∈l, ∀ j∈l, i<j → 2*i≤j) (hz : b≤z) :
    (∏ i∈l, Q 2 i)*a b≤a z := by
  induction l using Finset.strongInductionOn generalizing z with
  | _ l ih =>
    by_cases hl : l.Nonempty
    · let m := l.max' hl
      have hm : m∈l := l.max'_mem _
      obtain ⟨h₁,h₂⟩ := hh m hm
      have h₃ : ∀ i∈l.erase m,i≥b ∧ 2*i≤m := by
        intro i hi
        obtain ⟨h₄,h₅⟩ := Finset.mem_erase.mp hi
        have h₆ : i≤m := Finset.le_max' l _ h₅
        exact ⟨(hh _ h₅).1,ho _ h₅ _ hm (by omega)⟩
      have hs := Finset.erase_subset m l
      have h₄ := ih (l.erase m) (Finset.erase_ssubset hm) h₃
        (fun _ hi _ hj => ho _ (hs hi) _ (hs hj)) h₁
      rw [← Finset.mul_prod_erase _ _ hm, Nat.mul_assoc]
      exact Nat.le_trans (Nat.mul_le_mul_left _ h₄) (by rw [quot];exact term_mono h₂)
    rw [Finset.not_nonempty_iff_eq_empty.mp hl,Finset.prod_empty,Nat.one_mul]
    exact term_mono hz

theorem SpanWidth.bound (h : SpanWidth l k) (hb : 0<b)
    (hh : ∀ i∈l,i≥b ∧ 2*i≤z) (hz : b≤z) :
    (∏ i∈l, Q 2 i)*a b^k≤a z^k := by
  obtain ⟨f,hf,hg⟩ := h.color (by intro i hi;have := (hh _ hi).1;omega)
  have ha : ∀ i∈l,f i∈Finset.range k := fun i hi=>Finset.mem_range.mpr (hf i hi)
  have h₁ : ∀ t∈Finset.range k,(∏ i∈l.filter (fun i=>f i=t), Q 2 i)*a b≤a z := by
    intro t _
    apply span_project_chain _ _ hz
    · intro i hi
      exact hh _ (Finset.mem_filter.mp hi).1
    intro i hi j hj
    obtain ⟨hi,h₁⟩ := Finset.mem_filter.mp hi
    obtain ⟨hj,h₂⟩ := Finset.mem_filter.mp hj
    exact hg _ hi _ hj (h₁.trans h₂.symm)
  have h₂ := Finset.prod_le_prod' h₁
  rwa [Finset.prod_mul_distrib,Finset.prod_fiberwise_of_maps_to ha,
    Finset.prod_const,Finset.prod_const,Finset.card_range] at h₂

end A211384Rounding
#print axioms A211384Rounding.span_project_chain
#print axioms A211384Rounding.SpanWidth.bound
