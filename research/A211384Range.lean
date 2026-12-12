import A211384Stride

/-!
# A211384 prime candidates through 250000

For each modulus, separate the cofactors at 2 and 3 from the at most
seven remaining prime cofactors. The latter have index at most 50000.
Three applications of the resulting growth estimate suffice to make
the exponent smaller than the lower bound in A211384Stride.
-/

namespace A211384Range
set_option maxRecDepth 6000
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384Prefix Finset

private theorem modulus_bound {m n B : ℕ} (hn : 0 < n) (hl : n ≤ 250000) (hm : n ≤ 2*m)
    (hmax : a 50000 ≤ 2^207) (hb : a m ≤ 2^B) :
    n.properDivisors.lcm a ≤ 2^(2*B+1449) := by
  let U : Finset ℕ := {2,3}
  let S := n.primeFactors \ U
  let T := n.primeFactors ∩ U
  have h5 (p : ℕ) (hp : p ∈ S) : 5 ≤ p := by
    obtain ⟨hp,hu⟩ := mem_sdiff.mp hp
    have h := Nat.prime_of_mem_primeFactors hp
    simp only [U,mem_insert,mem_singleton,not_or] at hu
    obtain ⟨i,hi⟩ := h.odd_of_ne_two hu.1
    have := h.two_le
    omega
  have hc : #S ≤ 7 := by
    have hl' : 5^(#S) ≤ n := by
      rw [← prod_const]
      refine (Finset.prod_le_prod (fun _ _ => Nat.zero_le _) h5).trans ?_
      refine le_trans ?_ (Nat.le_of_dvd hn (Nat.prod_primeFactors_dvd n))
      exact prod_le_prod_of_subset_of_one_le sdiff_subset (fun _ _ => Nat.zero_le _)
        (fun p hp _ => (Nat.prime_of_mem_primeFactors hp).pos)
    by_contra! h
    have ht := Nat.pow_le_pow_right (by decide : 0 < 5) h
    omega
  have hs : (∏ p ∈ S, a (n/p)) ≤ (2^207)^7 := by
    refine le_trans ?_ (Nat.pow_le_pow_right (by positivity) hc)
    rw [← prod_const]
    apply Finset.prod_le_prod (fun _ _ => Nat.zero_le _)
    intro p hp
    have ht : n/p ≤ n/5 := Nat.div_le_div_left (h5 p hp) (by decide)
    exact (A211384Prefix.increasing.monotone (show n/p ≤ 50000 by omega)).trans hmax
  have ht : (∏ p ∈ T, a (n/p)) ≤ (2^B)^2 := by
    have hT : #T ≤ 2 := (card_le_card inter_subset_right).trans (by decide)
    refine le_trans ?_ (Nat.pow_le_pow_right (by positivity) hT)
    rw [← prod_const]
    apply Finset.prod_le_prod (fun _ _ => Nat.zero_le _)
    intro p hp
    have h2 := (Nat.prime_of_mem_primeFactors (mem_inter.mp hp).1).two_le
    have hi : n/p ≤ n/2 := Nat.div_le_div_left h2 (by decide)
    exact (A211384Prefix.increasing.monotone (show n/p ≤ m by omega)).trans hb
  have hpos : 0 < ∏ p ∈ n.primeFactors, a (n/p) := by
    apply prod_pos
    intro p hp
    exact A211384Research.positive _ (Nat.div_pos (Nat.le_of_dvd hn (Nat.dvd_of_mem_primeFactors hp))
      (Nat.prime_of_mem_primeFactors hp).pos)
  have hm' := Nat.le_of_dvd hpos (lcm_dvd_of_cofactors
    (fun p hp => dvd_prod_of_mem (fun p => a (n/p)) hp) hn)
  have hprod := Nat.mul_le_mul hs ht
  have hed : (∏ p ∈ S, a (n/p)) * (∏ p ∈ T, a (n/p)) =
      ∏ p ∈ n.primeFactors, a (n/p) := by
    rw [← Finset.prod_union (show Disjoint S T from
      disjoint_left.mpr (fun p hp hp' => (mem_sdiff.mp hp).2 (mem_inter.mp hp').2))]
    have : S ∪ T = n.primeFactors := by
      ext p
      by_cases hp : p ∈ U <;> simp [S,T,hp]
    rw [this]
  rw [hed,← pow_mul,← pow_mul,← pow_add,show 207*7+B*2 = 2*B+1449 by omega] at hprod
  exact hm'.trans hprod

private theorem grow {m n B : ℕ} (hn : 2 ≤ n) (hl : n ≤ 250000) (hm : n ≤ 2*m)
    (hmax : a 50000 ≤ 2^207) (hb : a m ≤ 2^B) : a n ≤ 2^(2*B+1467) := by
  have aux (i : ℕ) (hi : 2 ≤ i) (hile : i ≤ n) : a i ≤ i*2^(2*B+1449) := by
    induction i with
    | zero => omega
    | succ i ih =>
      by_cases he : i+1 = 2
      · rw [he,show a 2 = 3 by decide]
        have := Nat.pow_le_pow_right (by decide : 0 < 2) (show 2 ≤ 2*B+1449 by omega)
        omega
      have hM := modulus_bound (by omega : 0 < i+1) (by omega) (by omega) hmax hb
      rw [recurrence _ (by omega),Nat.add_sub_cancel,add_mul,one_mul,Nat.succ_mul]
      exact Nat.add_le_add ((Nat.div_mul_le_self _ _).trans (ih (by omega) (by omega))) hM
  refine (aux n hn le_rfl).trans ?_
  rw [show 2*B+1467 = 18+(2*B+1449) by omega,pow_add 2 18]
  exact Nat.mul_le_mul_right _ (hl.trans (by decide : 250000 ≤ (2:ℕ)^18))

theorem exponent {p j : ℕ} (hl : 2 ≤ p) (hu : p ≤ 250000) (he : a p = 4^j) :
    j ≤ 5962 := by
  have hmax : a 50000 ≤ 2^207 := by
    rw [← A211384Fifty.exact_lookup _ (by decide) le_rfl]
    decide +kernel
  have h1 := grow (by decide : 2 ≤ 100000) (by decide) (by decide) hmax hmax
  have h2 := grow (by decide : 2 ≤ 125000) (by decide) (by decide) hmax h1
  have h3 := grow hl hu (by omega) hmax h2
  rw [he,show (4:ℕ)=2^2 by decide,← pow_mul] at h3
  have := (Nat.pow_le_pow_iff_right (by decide : 1 < (2:ℕ))).mp h3
  omega

/-- A divisor of the halfway index in this interval would force the
exponent above the bound just proved. -/
theorem no_middle {p j d : ℕ} (hp : p.Prime) (hr : p%12 = 11)
    (he : a p = 4^j) (hu : p ≤ 250000) (hd : d ∣ (p-1)/2)
    (hl : 225 ≤ d) (ht : d ≤ 25000) : False := by
  have hj := exponent hp.two_le hu he
  have hj0 : 0 < j := by
    have h : p ≤ a p := A211384Prefix.increasing.id_le p
    by_contra! hz
    rw [show j = 0 by omega,pow_zero] at he
    omega
  have hodd : Odd d := by
    have h : ¬ 2 ∣ d := fun h => (show ¬ 2 ∣ (p-1)/2 by omega) (h.trans hd)
    exact Nat.odd_iff.mpr (by omega)
  have hdp := Nat.mul_dvd_mul_left 2 hd
  rw [show 2*((p-1)/2) = p-1 by omega] at hdp
  have hx : a (2*d) ∣ 4^j-1 := by
    rw [← he,OMA.A211384.prime_increment p (by omega) hp,Nat.add_sub_cancel]
    exact term_dvd hdp
  have hbig := A211384Stride.gap hl ht hodd hj0 hx
  omega

theorem prime_half {p j : ℕ} (hp : p.Prime) (hr : p%12 = 11)
    (he : a p = 4^j) (hu : p ≤ 250000) : ((p-1)/2).Prime := by
  let b := (p-1)/2
  have hb : 50009 ≤ b := by
    have := A211384Hundred.prime_lower hp hr he
    unfold b
    omega
  have hub : b ≤ 125000 := by unfold b; omega
  by_contra hn
  have hq := Nat.minFac_prime (show b ≠ 1 by omega)
  have hqd := Nat.minFac_dvd b
  have hq2 : b.minFac ≠ 2 := by
    intro ht
    rw [ht] at hqd
    unfold b at hqd
    omega
  have hq3 : b.minFac ≠ 3 := by
    intro ht
    rw [ht] at hqd
    unfold b at hqd
    omega
  have hq5 : 5 ≤ b.minFac := by
    obtain ⟨u,hu'⟩ := hq.odd_of_ne_two hq2
    have := hq.two_le
    omega
  have hsq := Nat.minFac_sq_le_self (show 0 < b by omega) hn
  obtain ⟨m,hm⟩ := hqd
  have hle : b.minFac ≤ m := by
    apply Nat.le_of_mul_le_mul_left _ hq.pos
    rw [← sq]
    exact hsq.trans_eq hm
  have hm' : m ∣ b := ⟨b.minFac,hm.trans (mul_comm ..)⟩
  have hhi : m ≤ 25000 := by
    have := Nat.mul_le_mul_right m hq5
    omega
  have hlo : 225 ≤ m := by
    by_contra! h
    obtain ⟨v,hv⟩ := hq.odd_of_ne_two hq2
    have := Nat.mul_le_mul (show b.minFac ≤ 223 by omega) (show m ≤ 224 by omega)
    omega
  exact no_middle hp hr he hu hm' hlo hhi

theorem prime_lower {p j : ℕ} (hp : p.Prime) (hr : p%12 = 11) (he : a p = 4^j) :
    100043 ≤ p := by
  have h := A211384Hundred.prime_lower hp hr he
  by_contra! hlt
  have hb := prime_half hp hr he (by omega)
  obtain rfl|rfl : p = 100019 ∨ p = 100031 := by omega
  · rcases (Nat.dvd_prime hb).mp (show 43 ∣ (100019-1)/2 by decide) with h|h <;> omega
  · rcases (Nat.dvd_prime hp).mp (by decide : 67 ∣ 100031) with h|h <;> omega

theorem lower {n : ℕ} (hn : 26 ≤ n) (h3 : 3 ∣ n) (hodd : ¬ 2 ∣ n)
    (hu : a n = a (n-1) + 1) (hp : IsPrimePow (a n)) : 30025805547 ≤ n :=
  A211384Research.index_lower (B:=100043)
    (fun _ hq hr h _ he => h.not_ge (prime_lower hq hr he)) hn h3 hodd hu hp

end A211384Range
