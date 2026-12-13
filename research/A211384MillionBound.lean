import A211384HalfMillion

/-! # Extending the exponent estimate to 1000000 using the endpoint at 250000 -/

namespace A211384Million
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384Prefix Finset
set_option maxRecDepth 8000

private theorem modulus_bound {m n B : ℕ} (hn : 0 < n) (hl : n ≤ 1000000) (hm : n ≤ 2*m)
    (hmax : a 250000 ≤ 2^460) (hb : a m ≤ 2^B) :
    n.properDivisors.lcm a ≤ 2^(2*B+3680) := by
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
  have hc : #S ≤ 8 := by
    have hl' : 5^(#S) ≤ n := by
      rw [← prod_const]
      refine (Finset.prod_le_prod (fun _ _ => Nat.zero_le _) h5).trans ?_
      refine le_trans ?_ (Nat.le_of_dvd hn (Nat.prod_primeFactors_dvd n))
      exact prod_le_prod_of_subset_of_one_le sdiff_subset (fun _ _ => Nat.zero_le _)
        (fun p hp _ => (Nat.prime_of_mem_primeFactors hp).pos)
    by_contra! h
    have ht := Nat.pow_le_pow_right (by decide : 0 < 5) h
    omega
  have hs : (∏ p ∈ S, a (n/p)) ≤ (2^460)^8 := by
    refine le_trans ?_ (Nat.pow_le_pow_right (by positivity) hc)
    rw [← prod_const]
    apply Finset.prod_le_prod (fun _ _ => Nat.zero_le _)
    intro p hp
    have ht : n/p ≤ n/5 := Nat.div_le_div_left (h5 p hp) (by decide)
    exact (A211384Prefix.increasing.monotone (show n/p ≤ 250000 by omega)).trans hmax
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
  rw [hed,← pow_mul,← pow_mul,← pow_add,show 460*8+B*2 = 2*B+3680 by omega] at hprod
  exact hm'.trans hprod

private theorem grow {m n B : ℕ} (hn : 2 ≤ n) (hl : n ≤ 1000000) (hm : n ≤ 2*m)
    (hmax : a 250000 ≤ 2^460) (hb : a m ≤ 2^B) : a n ≤ 2^(2*B+3700) := by
  have aux (i : ℕ) (hi : 2 ≤ i) (hile : i ≤ n) : a i ≤ i*2^(2*B+3680) := by
    induction i with
    | zero => omega
    | succ i ih =>
      by_cases he : i+1 = 2
      · rw [he,show a 2 = 3 by decide]
        have := Nat.pow_le_pow_right (by decide : 0 < 2) (show 2 ≤ 2*B+3680 by omega)
        omega
      have hM := modulus_bound (by omega : 0 < i+1) (by omega) (by omega) hmax hb
      rw [recurrence _ (by omega),Nat.add_sub_cancel,add_mul,one_mul,Nat.succ_mul]
      exact Nat.add_le_add ((Nat.div_mul_le_self _ _).trans (ih (by omega) (by omega))) hM
  refine (aux n hn le_rfl).trans ?_
  rw [show 2*B+3700 = 20+(2*B+3680) by omega,pow_add 2 20]
  exact Nat.mul_le_mul_right _ (hl.trans (by decide : 1000000 ≤ (2:ℕ)^20))

theorem exponent {p j : ℕ} (hl : 2 ≤ p) (hu : p ≤ 1000000) (he : a p = 4^j) :
    j ≤ 6470 := by
  have hmax : a 250000 ≤ 2^460 := by
    rw [← A211384Stream.checked.1]
    decide +kernel
  have h1 := grow (by decide : 2 ≤ 500000) (by decide) (by decide) hmax hmax
  have h2 := grow hl hu (by omega) hmax h1
  rw [he,show (4:ℕ)=2^2 by decide,← pow_mul] at h2
  have := (Nat.pow_le_pow_iff_right (by decide : 1 < (2:ℕ))).mp h2
  omega

end A211384Million
