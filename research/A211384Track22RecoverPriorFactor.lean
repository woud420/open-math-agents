import A211384Track22RecoverPriorSharpen

/-!
# A fixed multiplier threshold for every exceptional factor power
-/

namespace A211384Rounding.LastFall

variable {n p q z x y i j u v t b d c k l r s w : ℕ}

open Filter Finset

theorem prior_factor_power (m l : ℕ) (hz : 0 < z) (hp : IsPrime p)
    (ha : a (p*z)=modulus (p*z)) (hg : z^m < Q p z^l) :
    ∃ r ∈ z.primeFactors, r ≠ p ∧ r^m < spanRisePart p z r^l := by
  by_contra! he
  let e := z.primeFactors.erase p
  let f := spanRisePart p z
  have h₀ := return_full_quot hp hz ha (b:=∏ r∈e,f r)
    (prod_pos (fun _ hr => Nat.pos_of_dvd_of_pos (residual_dvd ..)
      (positive (Nat.mul_pos (Nat.zero_lt_of_lt hp.large)
        (tie_mass_div (mem_erase.mp hr).2).1))))
    (fun r hr hv => dvd_prod_of_mem _ (mem_erase.mpr ⟨hv,hr⟩))
  have h₁ : ∏ r ∈ e,f r^l ≤ ∏ r ∈ e,r^m :=
    prod_le_prod' fun r hr => he r (mem_erase.mp hr).2 (mem_erase.mp hr).1
  rw [prod_pow,prod_pow] at h₁
  exact hg.not_ge ((Nat.pow_le_pow_left h₀ _).trans (h₁.trans
    (Nat.pow_le_pow_left (Nat.le_of_dvd hz (Nat.dvd_trans
      (prod_dvd_prod_of_subset _ _ _ (erase_subset _ _))
      (Nat.prod_primeFactors_dvd z))) _)))

theorem prior_exceptional (m : ℕ) :
    ∀ᶠ z : ℕ in atTop, ∀ n p, Prior n → IsPrime p → 3^m+1 < p → p*z ≤ n →
      a (p*z)=modulus (p*z) → ReturnFactor p z m := by
  filter_upwards [prior_threshold m 1,eventually_ge_atTop 1] with z hz hl
  intro n p h hp ht hn ha
  have hh := hz n p h ht hn
  rw [Nat.one_mul] at hh
  simpa [ReturnFactor] using prior_factor_power m 1 hl hp ha (by simpa using hh)

theorem prior_exceptional_small :
    ∀ᶠ z : ℕ in atTop, ∀ n p, Prior n → IsPrime p → 3 ≤ p → p*z ≤ n →
      a (p*z)=modulus (p*z) →
      ∃ r ∈ z.primeFactors, r ≠ p ∧ r^3 < spanRisePart p z r^5 := by
  filter_upwards [prior_triple 1,eventually_ge_atTop 1] with z hz hl
  intro n p h hp ht hn ha
  exact prior_factor_power 3 5 hl hp ha (by simpa using hz n p h ht hn)

theorem prior_exceptional_descent (m : ℕ) :
    ∀ᶠ z : ℕ in atTop, ∀ p q, Peak p q z → 3^m+1 < q → ¬z.Prime →
      (test p q z).oneSided (a (z-1)+2) → ¬ReturnFactor q z m →
      FailedComposite p q z ∧ Earlier (p*q*z) := by
  filter_upwards [prior_exceptional m,eventually_ge_atTop 27] with z hz hl
  intro p q h hq hc hs hh
  apply h.test_descent (by omega) hc
  intro hf
  exact hh (hz _ _ h.before h.pair.right hq (by
    rw [Nat.mul_assoc];exact Nat.le_mul_of_pos_left _ (Nat.zero_lt_of_lt h.pair.left.large))
    (h.step_resets (by omega) (by omega) hs hf).2.2)

end A211384Rounding.LastFall

#print axioms A211384Rounding.LastFall.prior_factor_power
#print axioms A211384Rounding.LastFall.prior_exceptional
#print axioms A211384Rounding.LastFall.prior_exceptional_small
#print axioms A211384Rounding.LastFall.prior_exceptional_descent
