import A211384Track22FiniteSpanGridSlice

/-!
# Cost of the missing prime powers depends on their count
-/
namespace A211384Rounding

variable {p q r s t x y n d f k m u v w : Nat}

variable {i B : Nat}

theorem span_hidden_bound (hi : i∣x) (hx : 0<x) (hb : 1<B) :
    (∏ r ∈ spanHidden x B i, r^x.factorization r) ≤ B^(spanShort x B).card*i := by
  have hi' := Nat.pos_of_dvd_of_pos hi hx
  have hv := Nat.div_pos (Nat.le_of_dvd hx hi) hi'
  have hh : ∀ r∈spanHidden x B i, r^((x/i).factorization r) ≤ (if r<B then B else 1) := by
    intro r hr
    obtain ⟨hr,hr'⟩ := Finset.mem_filter.mp hr
    have hp := (Nat.mem_primeFactors.mp hr).1
    have hm := span_slice_bounds hp.one_lt hb
    split
    · have ht : (x/i).factorization r < Nat.log r (B-1)+1 :=
        Nat.lt_of_not_ge fun he=>hr' ((hp.pow_dvd_iff_le_factorization hv.ne').mpr he)
      exact (hm.2.1 _ (Nat.pow_lt_pow_right hp.one_lt ht)).le
    rename_i h
    rw [hm.2.2 (by omega)] at hr'
    have ht : (x/i).factorization r=0 := by
      by_contra h
      have he := (hp.pow_dvd_iff_le_factorization hv.ne').mpr
        (by omega : 1≤(x/i).factorization r)
      exact hr' (by rwa [Nat.pow_one] at he)
    rw [ht,Nat.pow_zero]
  have h₀ : (∏ r ∈ spanHidden x B i, r^((x/i).factorization r)) ≤ B^(spanShort x B).card := by
    apply Nat.le_trans (Finset.prod_le_prod' hh)
    rw [← Finset.prod_filter,Finset.prod_const]
    apply Nat.pow_le_pow_right (by omega)
    apply Finset.card_le_card
    exact Finset.filter_subset_filter _ (Finset.filter_subset ..)
  have h₁ : (∏ r ∈ spanHidden x B i, r^i.factorization r) ≤ i := by
    apply Nat.le_of_dvd hi'
    conv => rhs;rw [Nat.prod_primeFactors_pow_factorization hi'.ne']
    apply Nat.dvd_trans (b:=∏ r∈(spanHidden x B i).filter (· ∈i.primeFactors),r^i.factorization r)
    · rw [Finset.prod_filter]
      apply Finset.prod_dvd_prod_of_dvd
      intro r hr
      split
      · exact Nat.dvd_refl _
      rename_i h
      have hl := (Nat.mem_primeFactors.mp (Finset.mem_filter.mp hr).1).1
      have ht : i.factorization r=0 := by
        by_contra h₁
        have he := (hl.pow_dvd_iff_le_factorization hi'.ne').mpr (by omega : 1≤ i.factorization r)
        rw [Nat.pow_one] at he
        exact h (Nat.mem_primeFactors.mpr ⟨hl,he,hi'.ne'⟩)
      rw [ht,Nat.pow_zero]
    exact Finset.prod_dvd_prod_of_subset _ _ _ fun r hr=>(Finset.mem_filter.mp hr).2
  apply Nat.le_trans _ (Nat.mul_le_mul h₀ h₁)
  rw [←Finset.prod_mul_distrib]
  apply Finset.prod_le_prod'
  intro r hr
  rw [← Nat.pow_add]
  exact Nat.pow_le_pow_right (Nat.mem_primeFactors.mp (Finset.mem_filter.mp hr).1).1.pos
    (by rw [Nat.factorization_div hi,Finsupp.tsub_apply];omega)

end A211384Rounding
#print axioms A211384Rounding.span_hidden_bound
