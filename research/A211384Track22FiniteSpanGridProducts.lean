import A211384Track22FiniteSpanGridBunch

/-!
# Distinct subsets produce distinct odd divisors
-/
namespace A211384Rounding

variable {p q r s t x y n d f k m u v w : Nat}

variable {z : Nat} {e f : Finset Nat}

def spanRoot (e : Finset Nat) := ∏ p∈e,p

theorem span_root_dvd (he : ∀ p∈e, Factor z p) : spanRoot e∣z := by
  induction e using Finset.induction_on with
  | empty => simp [spanRoot]
  | @insert p e hp ih =>
    have fp := he p (Finset.mem_insert_self ..)
    have h₀ : ∀ r∈e, Factor z r :=
      fun r hr=>he r (Finset.mem_insert_of_mem hr)
    have h₁ : Nat.Coprime p (spanRoot e) := Nat.Coprime.prod_right
      (fun r hr=>fp.coprime (h₀ r hr) (fun h=>hp (h.symm ▸ hr)))
    rw [spanRoot,Finset.prod_insert hp]
    exact h₁.mul_dvd_of_dvd_of_dvd fp.dvd (ih h₀)

theorem span_root_le (hn : 0<e.card) (he : ∀ p∈e, 2<p) : 1<spanRoot e := by
  have hl : 3^e.card≤spanRoot e := by
    rw [←Finset.prod_const]
    exact Finset.prod_le_prod' (fun p hp=>he p hp)
  exact Nat.lt_of_lt_of_le (Nat.one_lt_pow (by omega) (by decide : 1<3)) hl

theorem span_root_odd (he : ∀ p∈e, Factor z p ∧ 2<p) : ¬2∣spanRoot e := by
  unfold spanRoot
  exact Finset.prod_induction (fun p=>p) (fun x=>¬2∣x)
    (fun _ _ ha hb h=>Or.elim (Nat.prime_two.dvd_mul.mp h) ha hb)
    (by decide) (fun p hp=>odd_prime_not_even (he p hp).1.prime (he p hp).2)

theorem span_root_unique (he : ∀ p∈e, Factor z p)
    (hf : ∀ p∈f, Factor z p) (hh : spanRoot e=spanRoot f) :
    e=f := by
  have hs {e f : Finset Nat} (he : ∀ p∈e, Factor z p)
      (hf : ∀ p∈f, Factor z p) (hh : spanRoot e=spanRoot f) :
      e⊆f := by
    intro p hp
    by_contra hn
    have fp := he _ hp
    have h₀ : p∣spanRoot f := by rw [←hh];exact Finset.dvd_prod_of_mem (fun p=>p) hp
    have h₁ : Nat.Coprime p (spanRoot f) := Nat.Coprime.prod_right (fun r hr=>
      fp.coprime (hf r hr) (fun h=>hn (h.symm ▸ hr)))
    have h₂ := Nat.eq_one_of_dvd_one (h₁.gcd_eq_one ▸
      Nat.dvd_gcd (Nat.dvd_refl p) h₀ : p∣1)
    have := fp.prime.large
    omega
  exact Finset.Subset.antisymm (hs he hf hh) (hs hf he hh.symm)

end A211384Rounding
#print axioms A211384Rounding.span_root_dvd
#print axioms A211384Rounding.span_root_le
#print axioms A211384Rounding.span_root_odd
#print axioms A211384Rounding.span_root_unique
