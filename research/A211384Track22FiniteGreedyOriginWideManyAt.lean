import A211384Track22FiniteGreedyOriginWideManyCost

/-!
# Allowing a different valuation threshold at each row
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

variable {L : Finset Nat} {C : Nat→Nat}

def originManyAt (L : Finset Nat) (C : Nat→Nat) (t : Nat) :=
  L.filter (fun r=>(C r).factorization t<(a r).factorization t)

theorem origin_many_at_sum (hl : ∀ r∈L,0<r ∧ r<n ∧ r∣n)
    (hc : ∀ r∈L,0<C r) (ha : (originManyAt L C t).card≤k) :
    (∑ r∈L,(a r).factorization t)≤
      k*(modulus n).factorization t+(∏ r∈L,C r).factorization t := by
  let f := fun r=>(C r).factorization t<(a r).factorization t
  let g := fun r=>(a r).factorization t
  have hd := (part_spec n n (modulus n)).mp (Nat.dvd_refl _)
  have h₁ : ∀ r∈L.filter f,g r≤(modulus n).factorization t := by
    intro r hr
    obtain ⟨hr,h₁,h₂⟩ := hl _ (Finset.mem_filter.mp hr).1
    exact joint_value_dvd (positive hr) (modulus_pos _) (hd _ hr h₁ h₂) _
  have h₂ : ∀ r∈L.filter (fun r=>¬f r),g r≤(C r).factorization t :=
    fun r hr=>Nat.le_of_not_lt (Finset.mem_filter.mp hr).2
  have h₃ := Finset.sum_le_card_nsmul _ _ _ h₁
  have h₄ := Finset.sum_le_sum h₂
  simp only [smul_eq_mul] at h₃
  rw [←Finset.sum_filter_add_sum_filter_not _ f,Nat.factorization_prod (fun r hr=>(hc r hr).ne'),
    Finsupp.finsetSum_apply]
  exact Nat.add_le_add (le_trans h₃ (Nat.mul_le_mul_right _ ha))
    (le_trans h₄ (Finset.sum_le_sum_of_subset (Finset.filter_subset ..)))

theorem origin_many_at_divides (hl : ∀ r∈L,0<r ∧ r<n ∧ r∣n) (hc : ∀ r∈L,0<C r)
    (ha : ∀ t,Nat.Prime t → (originManyAt L C t).card≤k) :
    (∏ r∈L,a r)∣modulus n^k*(∏ r∈L,C r) := by
  have h₁ : ∀ r∈L,0<a r := fun _ hr=>positive (hl _ hr).1
  have h₂ := Nat.pow_pos (n:=k) (modulus_pos n)
  have h₃ := Finset.prod_pos hc
  apply (Nat.factorization_prime_le_iff_dvd (Finset.prod_pos h₁).ne'
    (Nat.mul_pos h₂ h₃).ne').mp
  intro t ht
  rw [Nat.factorization_prod (fun r hr=>(h₁ r hr).ne'),Finsupp.finsetSum_apply,
    origin_value_mul h₂ h₃,Nat.factorization_pow,
    Finsupp.smul_apply,smul_eq_mul]
  exact origin_many_at_sum hl hc (ha _ ht)

end A211384Rounding
#print axioms A211384Rounding.origin_many_at_sum
#print axioms A211384Rounding.origin_many_at_divides
