import A211384Track22FiniteReturnLogBudgetRamp

/-!
# The full set of distinct primes in a cost estimate
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem return_log_factor_set (hz : 26≤z) (hl : s=z.minFac)
    (he : s*x=z) (hm : m=(x.primeFactors.erase s).card) :
    ∃ S : Finset Nat, m+1=S.card ∧ (∏ y∈S,y)≤z ∧
      (∀ y∈S, Nat.Prime y ∧ s≤y) := by
  have ht : Nat.Prime s := by rw [hl];exact Nat.minFac_prime (by omega)
  let S := x.primeFactors.erase s
  have hx := Nat.pos_of_mul_pos_left (by omega : 0<s*x)
  have hd : (∏ r∈S, r)∣x := Nat.dvd_trans (Finset.prod_dvd_prod_of_subset _ _ _
    (Finset.erase_subset s x.primeFactors)) (Nat.prod_primeFactors_dvd _)
  have hp := Nat.mul_le_mul_left s (Nat.le_of_dvd hx hd)
  rw [he] at hp
  have hne : s∉S := Finset.notMem_erase _ _
  refine ⟨insert s S,by rw [Finset.card_insert_of_notMem hne,hm],?_,?_⟩
  · rw [Finset.prod_insert hne]
    exact hp
  intro y hy
  rcases Finset.mem_insert.mp hy with rfl|hv
  · exact ⟨ht,le_rfl⟩
  obtain ⟨h₁,h₂,_⟩ := Nat.mem_primeFactors.mp (Finset.mem_erase.mp hv).2
  refine ⟨h₁,?_⟩
  rw [hl]
  exact Nat.minFac_le_of_dvd h₁.two_le (Nat.dvd_trans h₂
    (by rw [←he];exact Nat.dvd_mul_left ..))

theorem return_log_factor_lower {S : Finset Nat} (hm : m+1=S.card)
    (hp : (∏ y∈S,y)≤z) (hl : ∀ y∈S, 2^i<y) :
    i*m+i≤Nat.log 2 z := by
  have hh := Finset.prod_le_prod (fun _ _=>Nat.zero_le (2^i)) (fun y hy=>(hl y hy).le)
  rw [Finset.prod_const,←Nat.pow_mul,←hm,Nat.mul_succ] at hh
  exact Nat.le_log_of_pow_le (by decide) (Nat.le_trans hh hp)

end A211384Rounding
#print axioms A211384Rounding.return_log_factor_set
#print axioms A211384Rounding.return_log_factor_lower
