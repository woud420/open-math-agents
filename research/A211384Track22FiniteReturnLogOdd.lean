import A211384Track22FiniteSquarePolynomial

/-!
# A logarithmic charge omitting the least prime
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

/-- The number of odd primes dividing a positive number, including a possible 3. -/
theorem return_log_odd (hx : 0<x) (hs : 1<s)
    (hl : ∀ r∈x.primeFactors, s≤r) :
    2*(x.primeFactors.erase s).card≤Nat.log 2 (s*x) := by
  let S := x.primeFactors.erase s
  have hd : (∏ r∈S, r)∣x := Nat.dvd_trans (Finset.prod_dvd_prod_of_subset _ _ _
    (Finset.erase_subset s x.primeFactors)) (Nat.prod_primeFactors_dvd _)
  have hv : 4^S.card≤s*(∏ r∈S, r) := by
    have aux (T : Finset Nat) (hh : T⊆S) (ht : 3∉T) : 4^T.card≤∏ r∈T, r := by
      rw [←Finset.prod_const]
      refine Finset.prod_le_prod (fun _ _=>Nat.zero_le _) (fun r hr=>?_)
      obtain ⟨hn,hp⟩ := Finset.mem_erase.mp (hh hr)
      have hm := hl r hp
      have : r≠3 := fun he=>ht (he ▸ hr)
      omega
    by_cases he : 3∈S
    · have hh := aux (S.erase 3) (Finset.erase_subset ..) (Finset.notMem_erase _ _)
      have hi := Finset.card_erase_add_one he
      rw [←hi,Nat.pow_succ',←Finset.mul_prod_erase _ _ he,←Nat.mul_assoc]
      exact Nat.mul_le_mul (by omega) hh
    exact Nat.le_trans (aux S (Finset.Subset.refl _) he) (Nat.le_mul_of_pos_left _ (by omega))
  apply Nat.le_log_of_pow_le (by decide)
  rw [Nat.pow_mul,show 2^2=4 by decide]
  exact Nat.le_trans hv (Nat.mul_le_mul_left _ (Nat.le_of_dvd hx hd))

open private flat_log_cost from A211384Track22FiniteSquareFlatCost

theorem return_log_extras (hz : 64≤z) (ht : 1<s) (hx : 0<x) (he : s*x=z)
    (hl : ∀ r∈x.primeFactors, s≤r) :
    2*((Nat.log 2 s+1)*(x.primeFactors.erase s).card)+6≤3*Nat.log 2 z := by
  have h₂ := Nat.le_log_of_pow_le (by decide : 1<2) (by omega : 2^6≤z)
  by_cases hh : Nat.log 2 s≤1
  · have hu := return_log_odd hx ht hl
    rw [he] at hu
    have := Nat.mul_le_mul_right (x.primeFactors.erase s).card (by omega : Nat.log 2 s+1≤2)
    omega
  have hv := Nat.mul_le_mul (Nat.pow_log_le_self 2 (by omega : s≠0))
    (Nat.pow_log_le_self 2 (by omega : x≠0))
  rw [←Nat.pow_add,he] at hv
  have hi := Nat.le_log_of_pow_le (by decide : 1<2) hv
  have hk := Nat.mul_le_mul (by omega : 2*(Nat.log 2 s+1)≤3*Nat.log 2 s)
    (Finset.card_le_card (Finset.erase_subset s x.primeFactors))
  rw [Nat.mul_assoc,Nat.mul_assoc 3] at hk
  have := flat_log_cost ht hx hl
  omega

end A211384Rounding
#print axioms A211384Rounding.return_log_odd
#print axioms A211384Rounding.return_log_extras
