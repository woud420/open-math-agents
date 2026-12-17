import A211384Dual18Exact

/-!
# Joint contraction of the recovered gcd and lcm

If a pair is not itself sufficient for the doubled divisibility,
its recovered gcd strictly contracts. Whenever the common factor
of the deleted terms gains more than two the lcm also contracts.
-/
namespace A211384Dual18
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy
open A211384Global A211384Edge A211384Prong A211384GreedyTable.Fifth
open A211384GrowthTriple A211384Short A211384EvenTriple A211384Jump17 A211384Drop
set_option maxHeartbeats 3500000
set_option maxRecDepth 48000
variable {d p q r x y v t k m n : ℕ} {S : Finset ℕ}


variable {K : ℕ}

theorem ratio_shared (hp : p∈d.primeFactors) (hq : q∈d.primeFactors) :
    ratio d {p,q} * afterShared d p q = mult 2 d * sharedRows d p q := by
  obtain ⟨_,hp',hd⟩ := Nat.mem_primeFactors.mp hp
  have h := exact_shared (Nat.pos_of_ne_zero hd) hp' (Nat.dvd_of_mem_primeFactors hq)
  rw [mul_assoc _ (mult 2 (d/p)),←ratio_two hp hq,mul_comm (gain _ _),
    ←mul_assoc,mul_comm (afterShared _ _ _)] at h
  exact Nat.eq_of_mul_eq_mul_right (gain_pos (row_pos hp) _) h

theorem no_cover (hv : mult 2 d=2) (hp : p∈d.primeFactors) (hq : q∈d.primeFactors)
    (hf : ¬Family d 2 {p,q}) :
    3*afterShared d p q ≤ 2*sharedRows d p q := by
  have hs : ({p,q} : Finset ℕ) ⊆ d.primeFactors := by
    intro i hi
    rcases Finset.mem_insert.mp hi with rfl|hi
    · exact hp
    exact (Finset.mem_singleton.mp hi).symm ▸ hq
  have hh := min_greater hs (Finset.insert_nonempty ..) hf
  rw [←hv,←ratio_shared hp hq]
  exact Nat.mul_le_mul_right _ hh

theorem pair_contract (hv : mult 2 d=2) (hp : p∈d.primeFactors) (hq : q∈d.primeFactors)
    (hk : K≤ mult 2 (d/p)) (hk' : K≤ mult 2 (d/q)) :
    K*afterShared d p q ≤ 2*sharedRows d p q ∨
    K*afterUnion d p q ≤ 2*unionRows d p q := by
  have h₀ := ratio_two hp hq
  have h₁ := Nat.mul_le_mul hk hk'
  by_cases hh : K≤ratio d {p,q}
  · left
    rw [←hv,←ratio_shared hp hq]
    exact Nat.mul_le_mul_right _ hh
  right
  obtain ⟨_,hp',hd⟩ := Nat.mem_primeFactors.mp hp
  rw [←hv,←exact_union (Nat.pos_of_ne_zero hd) hp' (Nat.dvd_of_mem_primeFactors hq)]
  apply Nat.mul_le_mul_right
  by_contra! hg
  exact (Nat.mul_lt_mul_of_lt_of_lt hg (lt_of_not_ge hh)).not_ge (h₀ ▸ h₁)

theorem first_pair_contract (hd : 7≤d) (hv : mult 2 d=2) (he : ¬Prior d) :
    ∃ p q : ℕ, p∈d.primeFactors ∧ q∈d.primeFactors ∧ p≠q ∧
      12000≤d/p ∧ 12000≤d/q ∧
      (2^35*afterShared d p q ≤ sharedRows d p q ∨
       2^35*afterUnion d p q ≤ unionRows d p q) := by
  obtain ⟨_,⟨p,q,hp,hq,hpq,h₁,h₂⟩,h₃⟩ := broad hd hv he
  refine ⟨p,q,hp,hq,hpq,h₁,h₂,?_⟩
  have := pair_contract hv hp hq (h₃ p hp h₁) (h₃ q hq h₂)
  omega

theorem union_contract (hd : 7≤d) (hv : mult 2 d=2) (he : ¬Prior d) :
    ∃ p∈largeRows d, ∃ q∈largeRows d, p≠q ∧
      83*afterUnion d p q ≤ 2*unionRows d p q ∧
      (3*afterShared d p q ≤ 2*sharedRows d p q ∨ Family d 2 {p,q}) := by
  obtain ⟨p,hp,q,hq,hpq,hg⟩ := (broad_gain hd hv).resolve_left he
  have hp' := (Finset.mem_filter.mp hp).1
  have hq' := (Finset.mem_filter.mp hq).1
  refine ⟨p,hp,q,hq,hpq,?_,or_iff_not_imp_right.mpr (no_cover hv hp' hq')⟩
  rw [←hv,←exact_union (by omega : 0<d) (Nat.dvd_of_mem_primeFactors hp')
    (Nat.dvd_of_mem_primeFactors hq')]
  exact Nat.mul_le_mul_right _ hg

end A211384Dual18
#print axioms A211384Dual18.first_pair_contract
#print axioms A211384Dual18.union_contract
