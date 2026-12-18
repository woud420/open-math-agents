import A211384Track20LargerTriSeed
import A211384Track20LargerTriArity

/-!
# A large cofactor at a first failure of tripling
-/
namespace A211384Track20
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy
open A211384Global A211384Edge A211384Prong A211384GreedyTable.Fifth
open A211384GrowthTriple A211384Short A211384EvenTriple A211384Jump17 Finset
open A211384Dual18 A211384Edge18
set_option maxHeartbeats 25000000
set_option maxRecDepth 48000
variable {N n p q r d u v z m x y t k C H i B : ℕ}

open A211384Bit19
theorem large_tri_factor (hn : 1664100<n)
    (ha : a n<2^220*M n) (hb : mult 3 n<2^220) :
    ∃ q ∈ n.primeFactors, 150000≤n/q := by
  by_contra! hs
  have hc : n.primeFactors.card≤4 := by
    by_contra! hh
    have ht := Finset.card_pos.mp (show 0<n.primeFactors.card by omega)
    let p := n.primeFactors.min' ht
    have hp : p ∈ n.primeFactors := Finset.min'_mem _ _
    have hp' := Nat.prime_of_mem_primeFactors hp
    have hl : 12≤p := by
      have := (Nat.div_lt_iff_lt_mul hp'.pos).mp (hs p hp)
      omega
    have h₁ : 4 ≤ (n.primeFactors.erase p).card := by rw [Finset.card_erase_of_mem hp];omega
    have h₂ : 150000≤ ∏ q ∈ n.primeFactors.erase p, q := by
      apply tri_prod_four h₁
      intro q hq
      obtain ⟨he,hq⟩ := Finset.mem_erase.mp hq
      exact prime_gap hp' (Nat.prime_of_mem_primeFactors hq) hl
        (lt_of_le_of_ne (Finset.min'_le _ _ hq) (Ne.symm he))
    have hv : (∏ q ∈ n.primeFactors.erase p, q) * p ∣ n := by
      rw [Finset.prod_erase_mul _ (fun x => x) hp]
      exact Nat.prod_primeFactors_dvd _
    have h₃ := Nat.div_mul_cancel (Nat.dvd_of_mem_primeFactors hp)
    have h₄ := Nat.le_of_mul_le_mul_right ((Nat.le_of_dvd (by omega : 0<n) hv).trans_eq h₃.symm) hp'.pos
    exact (hs p hp).not_ge (h₂.trans h₄)
  have h₀ := few_cofactors (by omega) (by decide) hc hs
  have h₁ := Nat.mul_lt_mul_of_pos_right hb (pos _ (by omega : 0<n))
  rw [←mult_eq] at h₁
  exact (high_small_tri.trans_le (increasing.monotone (by omega : 4992000≤3*n))).not_ge
    (h₁.le.trans (Nat.mul_le_mul_left _ (ha.le.trans (Nat.mul_le_mul_left _ h₀))))

theorem high_ternary (he : ¬Decrease N) (hn : 150000≤n) (hl : 3*n<N) :
    2^220≤ mult 3 n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases h : n≤1664100
    · exact tri_seed_strong hn h
    by_contra! hb
    have h₀ := Nat.mul_le_mul_right (a (n-1)) (ih (n-1) (by omega) (by omega) (by omega))
    have h₁ := Nat.mul_le_mul_right (a n) (show mult 3 n≤2^220-1 by omega)
    rw [←mult_eq] at h₀ h₁
    have h₂ := increasing (by omega : 3*(n-1)<3*n)
    have h₃ := greedy n (by omega)
    obtain ⟨q,hq,hz⟩ := large_tri_factor (by omega : 1664100<n) (by omega) hb
    obtain ⟨hp,hd,_⟩ := Nat.mem_primeFactors.mp hq
    have h₄ := Nat.div_lt_self (by omega : 0<n) hp.one_lt
    have h₅ := ih (n/q) h₄ hz (by omega)
    have h₆ := mono_product he (by decide : 0<3) (by omega : 1<n/q) hp.pos
      (.inl (by decide)) (by rwa [mul_assoc,Nat.mul_div_cancel' hd])
    rw [Nat.mul_div_cancel' hd] at h₆
    exact hb.not_ge (h₅.trans h₆)

end A211384Track20
#print axioms A211384Track20.large_tri_factor
#print axioms A211384Track20.high_ternary
