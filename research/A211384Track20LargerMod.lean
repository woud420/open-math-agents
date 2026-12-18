import A211384Track20LargerArity

/-!
# A large odd cofactor at every low binary crossing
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
set_option exponentiation.threshold 2500
theorem large_odd_factor (he : ¬Decrease N) (hn : 2500000<n) (hl : 2*n≤N)
    (ha : a n<2^122*M n) (hb : mult 2 n<2^122) :
    ∃ q ∈ n.primeFactors, q≠2 ∧ 120000≤n/q := by
  by_contra! hs
  by_cases hh : 2∣n
  · obtain ⟨x,hx⟩ := hh
    have h₁ := one_cofactor hn Nat.prime_two hx hs (B:=2^98) (by decide)
      (fun _ h h' => high_half_two h (by omega))
    have h₂ := Nat.mul_lt_mul_of_pos_right hb (pos _ (by omega : 0<n))
    rw [←mult_eq,show 2*n=4*x by omega] at h₂
    have h₃ := high_tail he (m:=x) (by omega) (by omega)
    have h₄ := Nat.mul_le_mul_left (2^122) h₁
    rw [←mul_assoc,←pow_mul,←pow_add] at h₄
    have h₅ := Nat.mul_le_mul_left (2^122) (ha.trans_le h₄).le
    rw [←mul_assoc,←pow_add] at h₅
    exact (h₃.trans (h₂.trans_le h₅)).not_ge (Nat.mul_le_mul_right _ (by decide))
  have h₁ : ∀ q ∈ n.primeFactors, n/q<120000 := fun q hq =>
    hs q hq (by rintro rfl;exact hh (Nat.dvd_of_mem_primeFactors hq))
  have h₂ := thin_cofactors (by omega) (B:=20) (k:=4) (by decide)
    (by decide) (by omega) (Finset.Subset.refl _) h₁
  have h₃ := few_cofactors (by omega) (by decide) h₂ h₁
  have h₄ := Nat.mul_le_mul_left (2^122) h₃
  exact (ha.trans_le h₄).not_ge ((high_small_mod.trans (increasing hn)).le)

theorem high_binary (he : ¬Decrease N) (hn : 120000≤n) (hl : 2*n<N) :
    2^122≤ mult 2 n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases h : n≤2500000
    · exact high_seed_two hn h
    by_contra! hb
    have h₀ := Nat.mul_le_mul_right (a (n-1)) (ih (n-1) (by omega) (by omega) (by omega))
    have h₁ := Nat.mul_le_mul_right (a n) (show mult 2 n≤2^122-1 by omega)
    rw [←mult_eq] at h₀ h₁
    have h₂ := increasing (by omega : 2*(n-1)<2*n)
    have h₃ := greedy n (by omega)
    obtain ⟨q,hq,hq',hz⟩ := large_odd_factor he (by omega : 2500000<n) hl.le (by omega) hb
    obtain ⟨hp,hd,_⟩ := Nat.mem_primeFactors.mp hq
    have h₄ := Nat.div_lt_self (by omega : 0<n) hp.one_lt
    have h₅ := ih (n/q) h₄ hz (by omega)
    have h₆ := mono_product he (by decide : 0<2) (by omega : 1<n/q) hp.pos
      (.inr (by have := hp.eq_two_or_odd;omega)) (by rwa [mul_assoc,Nat.mul_div_cancel' hd])
    rw [Nat.mul_div_cancel' hd] at h₆
    exact hb.not_ge (h₅.trans h₆)

end A211384Track20
#print axioms A211384Track20.large_odd_factor
#print axioms A211384Track20.high_binary
