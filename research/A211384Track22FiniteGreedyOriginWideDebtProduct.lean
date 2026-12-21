import A211384Track22FiniteGreedyOriginWideDebtSum

/-!
# Divisibility of the product of all weighted antichain bounds
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem origin_line_budget (hn : 0<n) (V : Finset Nat) :
    (∏ k∈V,originManyShare n (k+1))∣originDebt n := by
  have h₁ : ∀ k∈V,0<originManyShare n (k+1) := fun _ _=>origin_many_share_pos hn _
  apply (Nat.factorization_prime_le_iff_dvd (Finset.prod_pos h₁).ne' (origin_debt_pos hn).ne').mp
  intro t ht
  obtain ⟨S,hS,hL,h₂⟩ := origin_line_complement hn t
  rw [Nat.factorization_prod (fun _ h=>(h₁ _ h).ne'),Finsupp.finsetSum_apply]
  apply le_trans _ h₂
  apply origin_line_sum
  intro k hk w hw he
  exact origin_line_erase hL hn ht hw
    ((ht.pow_dvd_iff_le_factorization (h₁ _ hk).ne').mpr he)

theorem origin_line_power (hn : 0<n) (k : Nat) :
    originManyShare n k^k∣originDebt n := by
  apply Nat.dvd_trans _ (origin_line_budget hn (Finset.range k))
  have h₁ : originManyShare n k^k=∏ _j∈Finset.range k,originManyShare n k := by simp
  rw [h₁]
  exact Finset.prod_dvd_prod_of_dvd _ _ (fun _ h=>origin_many_nested hn (Finset.mem_range.mp h))

theorem origin_line_common (hn : 0<n) (h : OriginGreedyCommon n k q) :
    q^k∣originDebt n :=
  Nat.dvd_trans (pow_dvd_pow_of_dvd (origin_many_share_dvd h) _) (origin_line_power hn _)

end A211384Rounding
#print axioms A211384Rounding.origin_line_budget
#print axioms A211384Rounding.origin_line_power
#print axioms A211384Rounding.origin_line_common
