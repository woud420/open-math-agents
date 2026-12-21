import A211384Track22FiniteGreedyOriginWideDebtColumn

/-!
# A direct product bound from all earlier multipliers outside a typed charge
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

variable {S L : Finset Nat}

theorem origin_outer_cover (hi : 0< i)
    (hh : ∀ d,0<d → d∣i → d∈S ∨ a d∣c) :
    a i∣c*(∏ d∈S.filter (fun d=>d∣i),multiplier d) := by
  induction i using Nat.strong_induction_on with
  | h i ih =>
    rcases hh i hi (Nat.dvd_refl _) with he|he
    · have h₁ : i∈S.filter (fun d=>d∣i) := Finset.mem_filter.mpr ⟨he,Nat.dvd_refl _⟩
      rw [←Finset.mul_prod_erase _ multiplier h₁,Nat.mul_left_comm,←multiplier_eq hi]
      apply Nat.mul_dvd_mul_left
      apply (part_spec ..).mpr
      intro j hj hl hd
      apply Nat.dvd_trans (ih j hl hj (fun d hv h=>hh d hv (Nat.dvd_trans h hd)))
      apply Nat.mul_dvd_mul_left
      apply Finset.prod_dvd_prod_of_subset
      intro u hu
      obtain ⟨hu,h₂⟩ := Finset.mem_filter.mp hu
      exact Finset.mem_erase.mpr ⟨(lt_of_le_of_lt (Nat.le_of_dvd hj h₂) hl).ne,
        Finset.mem_filter.mpr ⟨hu,Nat.dvd_trans h₂ hd⟩⟩
    exact Nat.dvd_mul_right_of_dvd he _

theorem origin_outer_column_bound (h : ∀ d∈S,OriginFew L d) (hh : ∀ d∈S,0<multiplier d) :
    (∏ r∈L,∏ d∈S.filter (fun d=>d∣r),multiplier d)≤(∏ d∈S,multiplier d)^2 := by
  simp only [Finset.prod_filter]
  rw [Finset.prod_comm,←Finset.prod_pow]
  apply Finset.prod_le_prod'
  intro d hd
  rw [←Finset.prod_filter (fun r=>d∣r) (fun _=>multiplier d),Finset.prod_const]
  exact Nat.pow_le_pow_right (hh _ hd) (origin_many_few (h d hd))

end A211384Rounding
#print axioms A211384Rounding.origin_outer_cover
#print axioms A211384Rounding.origin_outer_column_bound
