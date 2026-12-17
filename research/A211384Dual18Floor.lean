import A211384Dual18Split

/-!
# A uniform lower bound for gains at the two large prime deletions

Use the whole product if at most eight rows reach the high threshold,
and a subfamily of six otherwise. The argument allows repeated primes
and even indices.
-/
namespace A211384Dual18
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy
open A211384Global A211384Edge A211384Prong A211384GreedyTable.Fifth
open A211384GrowthTriple A211384Short A211384EvenTriple A211384Jump17 A211384Drop
set_option maxHeartbeats 3500000
set_option maxRecDepth 48000
variable {d p q r x y v t k m n : ℕ} {S : Finset ℕ}

variable {K B : ℕ}

theorem wide_subset (d : ℕ) : wideRows d ⊆ largeRows d := by
  intro p hp
  obtain ⟨hp,hu⟩ := Finset.mem_filter.mp hp
  exact Finset.mem_filter.mpr ⟨hp,by omega⟩

theorem wide_lower (hd : 7≤d) (hv : mult 2 d=2) (he : ¬Prior d)
    (hs : S ⊆ wideRows d) :
    (2^36)^S.card ≤ ∏ p∈S, mult 2 (d/p) := by
  have h := (broad hd hv he).2.2
  apply Finset.pow_card_le_prod
  intro p hp
  obtain ⟨hp,hu⟩ := Finset.mem_filter.mp (hs hp)
  exact h p hp hu

theorem wide_global (hd : 7≤d) (hv : mult 2 d=2) (he : ¬Prior d)
    (hk : 39≤K) (hg : ¬Grows d (K+1)) :
    (2^36)^(wideRows d).card ≤ K^(d.primeFactors.card.choose 2)*2 := by
  have h₀ := wide_lower hd hv he (Finset.Subset.refl _)
  have h₁ := (all_small hk hg).overall (broad hd hv he).1
  apply h₀.trans
  apply le_trans _ h₁
  have hp : 0<(∏ p∈d.primeFactors, mult 2 (d/p)) :=
    Finset.prod_pos fun p hp => lt_of_lt_of_le (by decide) (mult_lower (row_pos hp) 2)
  exact Nat.le_of_dvd hp (Finset.prod_dvd_prod_of_subset _ _ _ (Finset.filter_subset ..))

theorem wide_local (hd : 7≤d) (hv : mult 2 d=2) (he : ¬Prior d)
    (hk : 39≤K) (hg : ¬Grows d (K+1)) (hb : 0<B)
    (hl : ∀ i, 0< i → i≤K → i∣B) (hm : m≤(wideRows d).card) :
    (2^36)^m ≤ K^(m.choose 2)*(2*B) := by
  obtain ⟨S,hs,rfl⟩ := Finset.exists_subset_card_eq hm
  have ht := hs.trans (wide_subset d)
  have hu := ht.trans (show largeRows d ⊆ d.primeFactors from Finset.filter_subset ..)
  have h₀ := (all_small hk hg).shrink hu
  have h₁ := ratio_upper (broad hd hv he).1 ht (by omega) hg hl
  exact (wide_lower hd hv he hs).trans ((h₀.aggregate hu).trans
    (Nat.mul_le_mul_left _ (Nat.le_of_dvd (by omega) h₁)))

theorem wide_count (hd : 7≤d) (hv : mult 2 d=2) (he : ¬Prior d) :
    2≤(wideRows d).card ∧ d.primeFactors.card≤(wideRows d).card+2 := by
  obtain ⟨p,q,hp,hq,hpq,hp',hq'⟩ := (broad hd hv he).2.1
  exact ⟨Finset.one_lt_card.mpr ⟨p,Finset.mem_filter.mpr ⟨hp,hp'⟩,
    q,Finset.mem_filter.mpr ⟨hq,hq'⟩,hpq⟩,short_count (low_double hd hv)⟩

theorem broad_gain (hd : 7≤d) (hv : mult 2 d=2) :
    Prior d ∨ Grows d 83 := by
  by_cases he : Prior d
  · exact .inl he
  right
  by_contra hg
  obtain ⟨h₀,h₁⟩ := wide_count hd hv he
  by_cases hm : 6≤(wideRows d).card
  · have hh : ∀ i : ℕ, 0< i → i≤82 → i∣97301577764381948734868316916891200 := by
      intro i hi hu
      exact (by decide +kernel : ∀ i : Fin 83, 0< i.val →
        i.val∣97301577764381948734868316916891200) ⟨i,by omega⟩ hi
    have h₂ := wide_local hd hv he (K:=82) (by decide) hg (by decide) hh hm
    revert h₂; decide
  have h₂ := wide_global hd hv he (K:=82) (by decide) hg
  have h₃ := h₂.trans (Nat.mul_le_mul_right 2 (Nat.pow_le_pow_right
    (by decide) (Nat.choose_le_choose 2 h₁)))
  have h₄ : (wideRows d).card≤5 := by omega
  interval_cases (wideRows d).card <;> revert h₃ <;> decide

end A211384Dual18
#print axioms A211384Dual18.wide_global
#print axioms A211384Dual18.wide_local
#print axioms A211384Dual18.broad_gain
