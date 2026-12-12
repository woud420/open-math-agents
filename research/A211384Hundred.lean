import A211384Fifty

/-!
# Halfway-term test for A211384 through 100000

Every earlier modulus through 100000 divides a product of at most
eight terms at indices at most 50000. This bounds the exponent by 840.
For each possible halfway index b we check that a b fails to divide
the product of the 840 possible values of 4^j-1.
-/

namespace A211384Hundred
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384Prefix Finset

private theorem count {n : ℕ} (hn : 0 < n) (hl : n ≤ 100000) :
    #n.primeFactors ≤ 8 := by
  let U : Finset ℕ := {2,3,5}
  let S := n.primeFactors \ U
  have h7 (p : ℕ) (hp : p ∈ S) : 7 ≤ p := by
    obtain ⟨hp,hu⟩ := mem_sdiff.mp hp
    have h := Nat.prime_of_mem_primeFactors hp
    simp only [U,mem_insert,mem_singleton,not_or] at hu
    obtain ⟨i,hi⟩ := h.odd_of_ne_two hu.1
    have := h.two_le
    omega
  have hb : 7^(#S) ≤ n := by
    rw [← prod_const]
    refine (Finset.prod_le_prod (fun _ _ => Nat.zero_le _) h7).trans ?_
    refine le_trans ?_ (Nat.le_of_dvd hn (Nat.prod_primeFactors_dvd n))
    exact prod_le_prod_of_subset_of_one_le (sdiff_subset) (fun _ _ => Nat.zero_le _)
      (fun p hp _ => (Nat.prime_of_mem_primeFactors hp).pos)
  have hc : #S ≤ 5 := by
    by_contra! h
    have ht := Nat.pow_le_pow_right (by decide : 0 < 7) h
    omega
  have ht := card_sdiff_add_card_inter n.primeFactors U
  have hu : #(n.primeFactors ∩ U) ≤ 3 := (card_le_card inter_subset_right).trans (by decide)
  change #S + _ = _ at ht
  omega

private theorem modulus_bound {n : ℕ} (hn : 0 < n) (hl : n ≤ 100000)
    (hmax : a 50000 ≤ 2^207) : n.properDivisors.lcm a ≤ (2^207)^8 := by
  have hpos : 0 < ∏ p ∈ n.primeFactors, a (n/p) := by
    apply prod_pos
    intro p hp
    exact A211384Research.positive _ (Nat.div_pos (Nat.le_of_dvd hn (Nat.dvd_of_mem_primeFactors hp))
      (Nat.prime_of_mem_primeFactors hp).pos)
  refine (Nat.le_of_dvd hpos (lcm_dvd_of_cofactors
    (fun p hp => dvd_prod_of_mem (fun p => a (n/p)) hp) hn)).trans ?_
  refine le_trans ?_ (Nat.pow_le_pow_right (by positivity) (count hn hl))
  rw [← prod_const]
  apply Finset.prod_le_prod (fun _ _ => Nat.zero_le _)
  intro p hp
  have ht : n/p ≤ n/2 := Nat.div_le_div_left (Nat.prime_of_mem_primeFactors hp).two_le (by decide)
  exact (A211384Prefix.increasing.monotone (show n/p ≤ 50000 by omega)).trans hmax

private theorem growth {n : ℕ} (hn : 2 ≤ n) (hl : n ≤ 100000)
    (hmax : a 50000 ≤ 2^207) : a n ≤ n*(2^207)^8 := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases he : n+1 = 2
    · rw [he,show a 2 = 3 by decide]; decide
    have hM := modulus_bound (by omega : 0 < n+1) hl hmax
    rw [recurrence _ (by omega),Nat.add_sub_cancel,add_mul,one_mul,Nat.succ_mul]
    exact Nat.add_le_add ((Nat.div_mul_le_self _ _).trans (ih (by omega) (by omega))) hM

private def good (f : ℕ → ℕ) (x : ℕ) : ℕ → Bool
  | 0 => true
  | i+1 => good f x i && x % f (23459+6*i) != 0

private theorem good_row {f : ℕ → ℕ} {x i k : ℕ} (h : good f x k = true) (hi : i < k) :
    ¬ f (23459+6*i) ∣ x := by
  induction k with
  | zero => omega
  | succ k ih =>
    rw [good,Bool.and_eq_true] at h
    by_cases he : i = k
    · subst k
      simpa only [bne_iff_ne,Nat.dvd_iff_mod_eq_zero] using h.2
    · exact ih h.1 (by omega)

set_option exponentiation.threshold 900 in
private theorem from_table {f : ℕ → ℕ} (hf : ∀ i, 0 < i → i ≤ 50000 → f i = a i)
    (hmax : f 50000 ≤ 2^207) (hcheck : good f (cover 840) 4424 = true)
    {p j : ℕ} (hp : p.Prime) (hr : p%12 = 11) (he : a p = 4^j) :
    100019 ≤ p := by
  have hp' := A211384Extension.prime_lower hp hr he
  by_contra! h
  have hl : p ≤ 100001 := by
    by_contra! h'
    obtain rfl : p = 100007 := by omega
    rcases (Nat.dvd_prime hp).mp (by decide : 97 ∣ 100007) with h|h <;> omega
  rw [hf _ (by decide) le_rfl] at hmax
  have hu := OMA.A211384.prime_increment p (by omega) hp
  have hbound := growth (by omega : 2 ≤ p-1) (by omega) hmax
  have ht := Nat.mul_le_mul_right ((2^207)^8) (show p-1 ≤ 100000 by omega)
  have hj0 : 0 < j := by
    have h' : p ≤ a p := A211384Prefix.increasing.id_le p
    by_contra! hz
    rw [show j=0 by omega,pow_zero] at he
    omega
  have hj' : j ≤ 840 := by
    by_contra! hz
    have hh := Nat.pow_le_pow_right (by decide : 0 < 4) hz
    have hx : 100000 * (2^207)^8 + 1 < 4^841 := by decide
    omega
  let i := (p-46919)/12
  have hi : i < 4424 := by unfold i; omega
  have hd : 23459+6*i ∣ p-1 := ⟨2,by unfold i; omega⟩
  apply good_row hcheck hi
  rw [hf _ (by omega) (by unfold i; omega)]
  have hu' : a (p-1) = 4^j-1 := by omega
  exact (term_dvd hd).trans (hu'.symm ▸ dvd_cover hj0 hj')

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem tested : good A211384Fifty.lookup (cover 840) 4424 = true := by
  decide +kernel

theorem prime_lower {p j : ℕ} (hp : p.Prime) (hr : p%12 = 11) (he : a p = 4^j) :
    100019 ≤ p :=
  from_table A211384Fifty.exact_lookup (by decide +kernel) tested hp hr he

theorem lower {n : ℕ} (hn : 26 ≤ n) (h3 : 3 ∣ n) (hodd : ¬ 2 ∣ n)
    (hu : a n = a (n-1) + 1) (hp : IsPrimePow (a n)) : 30011401083 ≤ n :=
  A211384Research.index_lower (B:=100019)
    (fun _ hq hr h _ he => h.not_ge (prime_lower hq hr he)) hn h3 hodd hu hp

end A211384Hundred
