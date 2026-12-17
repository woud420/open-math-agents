import A211384Dual18Broad

/-!
# Multiplying all losses in an arbitrary subfamily

Each new deletion costs at most the product of its pair gains with
earlier deletions. The quotient of the two lcms accounts for the rest.
-/
namespace A211384Dual18
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy
open A211384Global A211384Edge A211384Prong A211384GreedyTable.Fifth
open A211384GrowthTriple A211384Short A211384EvenTriple A211384Jump17 A211384Drop
set_option maxHeartbeats 3500000
set_option maxRecDepth 48000
variable {d p q r x y v t k m n : ℕ} {S : Finset ℕ}

variable {K B : ℕ}

theorem Small.shrink {T : Finset ℕ} (h : Small d K S) (ht : T ⊆ S) : Small d K T :=
  fun _ hp _ hq => h _ (ht hp) _ (ht hq)

theorem Small.aggregate (h : Small d (K+1) S) (hs : S ⊆ d.primeFactors) :
    (∏ p∈S, mult 2 (d/p)) ≤ K^(S.card.choose 2)*ratio d S := by
  induction S using Finset.induction_on with
  | empty => simp [ratio,basis,scaled]
  | @insert p S hp ih =>
    by_cases hn : S.Nonempty
    · have ht : S ⊆ d.primeFactors := (Finset.subset_insert ..).trans hs
      have hu : {p} ⊆ d.primeFactors := Finset.singleton_subset_iff.mpr (hs (by simp))
      have h₁ := cross_balance hu ht
      rw [ratio_one,Finset.singleton_union] at h₁
      have h₂ : cross d {p} S ∣ ∏ q∈S, gain (d/p) (d/q) := by
        apply (cross_dvd hu ht (Finset.singleton_nonempty _) hn).trans
        unfold pairs
        rw [Finset.lcm_singleton,normalize_eq]
        exact Finset.lcm_dvd fun q hq => Finset.dvd_prod_of_mem _ hq
      have h₃ : cross d {p} S ≤ K^S.card :=
        (Nat.le_of_dvd (Finset.prod_pos (fun _ _ => gain_pos
          (row_pos (hu (Finset.mem_singleton_self _))) _)) h₂).trans
          (Finset.prod_le_pow_card _ _ _ fun q hq => Nat.le_of_lt_succ
            (h p (by simp) q (by simp [hq]) (by rintro rfl;exact hp hq)))
      rw [Finset.prod_insert hp,Finset.card_insert_of_notMem hp,
        Nat.choose_succ_succ _ 1,Nat.choose_one_right,pow_add]
      apply (Nat.mul_le_mul_left _ (ih (h.shrink (Finset.subset_insert ..)) ht)).trans
      rw [mul_left_comm,←h₁,mul_comm (K^S.card),mul_assoc]
      exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ h₃)
    rw [Finset.not_nonempty_iff_eq_empty.mp hn]
    simp [←ratio_one]

theorem ratio_upper (h : Family d 2 d.primeFactors)
    (hs : S ⊆ largeRows d) (hk : 13≤K) (hg : ¬Grows d (K+1))
    (hl : ∀ i, 0< i → i≤K → i∣B) : ratio d S ∣ 2*B := by
  have h₀ : S ⊆ d.primeFactors := hs.trans (Finset.filter_subset ..)
  apply Nat.dvd_of_mul_dvd_mul_right (basis_pos h₀)
  rw [←scale_eq,scaled]
  apply Finset.lcm_dvd
  intro x hx
  rw [mult_eq]
  exact Nat.mul_dvd_mul (bound_of_gain h (hs hx) hk hg hl) (Finset.dvd_lcm hx)

theorem Small.overall (h : Small d (K+1) d.primeFactors)
    (hf : Family d 2 d.primeFactors) :
    (∏ p∈d.primeFactors, mult 2 (d/p)) ≤ K^(d.primeFactors.card.choose 2)*2 :=
  (h.aggregate hf.sub).trans (Nat.mul_le_mul_left _ (Nat.le_of_dvd (by decide)
    ((cover_iff hf.sub hf.inhabited).mp hf)))

end A211384Dual18
#print axioms A211384Dual18.Small.aggregate
#print axioms A211384Dual18.ratio_upper
