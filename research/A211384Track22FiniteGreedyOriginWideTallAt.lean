import A211384Track22FiniteGreedyOriginWideTallSelect

/-!
# A valuation count indexed by the grouped deletions
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

variable {K : Finset Nat} {C : Nat→Nat}

def originHeightAt (n : Nat) (K : Finset Nat) (C : Nat→Nat) (t : Nat) :=
  K.filter (fun r=>(C r).factorization t<(a (n/r)).factorization t)

theorem origin_height_at_sum (hl : ∀ r∈K,0<n/r ∧ n/r<n ∧ n/r∣n)
    (hc : ∀ r∈K,0<C r) (ha : (originHeightAt n K C t).card≤k) :
    (∑ r∈K,(a (n/r)).factorization t)≤
      k*(modulus n).factorization t+(∏ r∈K,C r).factorization t := by
  let f := fun r=>(C r).factorization t<(a (n/r)).factorization t
  let g := fun r=>(a (n/r)).factorization t
  have hd := (part_spec n n (modulus n)).mp (Nat.dvd_refl _)
  have h₁ : ∀ r∈K.filter f,g r≤(modulus n).factorization t := by
    intro r hr
    obtain ⟨hr,h₁,h₂⟩ := hl _ (Finset.mem_filter.mp hr).1
    exact joint_value_dvd (positive hr) (modulus_pos _) (hd (n/r) hr h₁ h₂) _
  have h₂ : ∀ r∈K.filter (fun r=>¬f r),g r≤(C r).factorization t :=
    fun r hr=>Nat.le_of_not_lt (Finset.mem_filter.mp hr).2
  have h₃ := Finset.sum_le_card_nsmul _ _ _ h₁
  have h₄ := Finset.sum_le_sum h₂
  simp only [smul_eq_mul] at h₃
  rw [←Finset.sum_filter_add_sum_filter_not _ f,Nat.factorization_prod (fun r hr=>(hc r hr).ne'),
    Finsupp.finsetSum_apply]
  exact Nat.add_le_add (le_trans h₃ (Nat.mul_le_mul_right _ ha))
    (le_trans h₄ (Finset.sum_le_sum_of_subset (Finset.filter_subset ..)))

theorem origin_height_at_divides (hl : ∀ r∈K,0<n/r ∧ n/r<n ∧ n/r∣n) (hc : ∀ r∈K,0<C r)
    (ha : ∀ t,Nat.Prime t → (originHeightAt n K C t).card≤k) :
    (∏ r∈K,a (n/r))∣modulus n^k*(∏ r∈K,C r) := by
  have h₁ : ∀ r∈K,0<a (n/r) := fun _ hr=>positive (hl _ hr).1
  have h₂ := Nat.pow_pos (n:=k) (modulus_pos n)
  have h₃ := Finset.prod_pos hc
  apply (Nat.factorization_prime_le_iff_dvd (Finset.prod_pos h₁).ne'
    (Nat.mul_pos h₂ h₃).ne').mp
  intro t ht
  rw [Nat.factorization_prod (fun r hr=>(h₁ r hr).ne'),Finsupp.finsetSum_apply,
    origin_value_mul h₂ h₃,Nat.factorization_pow,
    Finsupp.smul_apply,smul_eq_mul]
  exact origin_height_at_sum hl hc (ha _ ht)

end A211384Rounding
#print axioms A211384Rounding.origin_height_at_sum
#print axioms A211384Rounding.origin_height_at_divides
