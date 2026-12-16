import A211384TripleSplitPrime

/-!
# Bounding the number of prime divisors from the complementary factors
-/
namespace A211384GrowthTriple
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy
open A211384Global A211384Edge A211384Prong A211384Tri A211384GreedyTable.Fifth
set_option maxHeartbeats 400000
set_option maxRecDepth 48000
variable {N n p q r d u v z m x y l : ℕ}

open A211384Short.Triple
variable {k t s : ℕ}

theorem bound_omega (hn : 1664100<n) (ha : ∀ p ∈ n.primeFactors, n/p<48000) :
    n.primeFactors.card≤3 := by
  have ht : ∀ p ∈ n.primeFactors, 37≤p := by
    intro p hp
    have hl := (Nat.div_lt_iff_lt_mul (Nat.prime_of_mem_primeFactors hp).pos).mp (ha p hp)
    have h₀ := Nat.prime_of_mem_primeFactors hp
    by_contra! h₁
    have h₂ : p=35 ∨ p=36 := by omega
    rcases h₂ with rfl|rfl
    · exact (by decide : ¬Nat.Prime 35) h₀
    exact (by decide : ¬Nat.Prime 36) h₀
  by_contra! h₀
  obtain ⟨p,hp⟩ := Finset.card_pos.mp (show 0<n.primeFactors.card by omega)
  let s := n.primeFactors.erase p
  have hs : 3 ≤ s.card := by rw [show s=n.primeFactors.erase p by rfl,Finset.card_erase_of_mem hp];omega
  have h₁ : 37^3 ≤ ∏ q ∈ s, q := by
    apply (Nat.pow_le_pow_right (by decide : 0<37) hs).trans
    rw [←Finset.prod_const]
    exact Finset.prod_le_prod (fun _ _ => Nat.zero_le _) (fun i hi => ht i (Finset.mem_erase.mp hi).2)
  have hv : (∏ q ∈ s, q) * p ∣ n := by
    rw [show s=n.primeFactors.erase p by rfl,Finset.prod_erase_mul n.primeFactors (fun x => x) hp]
    exact Nat.prod_primeFactors_dvd _
  have h₂ := Nat.le_of_dvd (show 0<n by omega) hv
  have h₃ := Nat.div_mul_cancel (Nat.dvd_of_mem_primeFactors hp)
  have h₄ := Nat.le_of_mul_le_mul_right (h₂.trans_eq h₃.symm) (Nat.prime_of_mem_primeFactors hp).pos
  have := ha p hp
  omega

theorem general_modulus {b : ℕ} (hb : 0<b) (hn : 1<n) (ha : ∀ p ∈ n.primeFactors, n/p<b)
    (hc : n.primeFactors.card≤3) : M n ≤ a b ^ 3 := by
  let P := ∏ p ∈ n.primeFactors, a (n/p)
  have hP : M n ∣ P := A211384Drop.from_cofactors (by omega)
    (fun p hp => Finset.dvd_prod_of_mem (fun p => a (n/p)) hp)
  have hh : 0<P := Finset.prod_pos (s:=n.primeFactors) (f:=fun p => a (n/p)) (fun p hp => pos (n/p) (Nat.div_pos
    (Nat.le_of_dvd (by omega : 0<n) (Nat.dvd_of_mem_primeFactors hp))
    (Nat.prime_of_mem_primeFactors hp).pos))
  apply (Nat.le_of_dvd hh hP).trans
  have hl : P ≤ ∏ _ ∈ n.primeFactors, a b :=
    Finset.prod_le_prod (s:=n.primeFactors) (f:=fun p => a (n/p)) (g:=fun _ => a b)
      (fun _ _ => Nat.zero_le _) (fun i hi => increasing.monotone (ha i hi).le)
  rw [Finset.prod_const] at hl
  exact hl.trans (Nat.pow_le_pow_right (pos b hb) hc)

theorem bound_modulus (hn : 1664100<n) (ha : ∀ p ∈ n.primeFactors, n/p<48000) :
    M n ≤ a 48000 ^ 3 :=
  general_modulus (by decide) (by omega) ha (bound_omega hn ha)

end A211384GrowthTriple
#print axioms A211384GrowthTriple.bound_omega
#print axioms A211384GrowthTriple.bound_modulus
