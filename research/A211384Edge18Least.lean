import A211384Edge18FullRange

/-!
# Simultaneous relative restrictions on every prime pair of the least counterexample
-/
namespace A211384Edge18
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy
open A211384Global A211384Edge A211384Prong A211384GreedyTable.Fifth
open A211384GrowthTriple A211384Short A211384EvenTriple A211384Jump17 Finset
set_option maxHeartbeats 3000000
set_option maxRecDepth 4800
variable {N n p q r d u v z m x y t k C H i B : ℕ}

open A211384Dual18

theorem least_pair (h : A211384GreedyTable.Fifth.Minimal d)
    (hp : p∈d.primeFactors) (hq : q∈d.primeFactors) (ho : p<q) :
    let A := mult p (d/p)*mult 2 (d/q)
    let D := mult q (d/q)*mult 2 (d/p)
    q^12*A^5 ≤ (2*p)^12*D^5 ∧ (∀ i, 0< i → 4^i*p≤q → 28^i*A<D) := by
  have hd := h.large
  have h₀ := Nat.mul_div_cancel' (Nat.dvd_of_mem_primeFactors hp)
  have h₁ := Nat.mul_div_cancel' (Nat.dvd_of_mem_primeFactors hq)
  have hh : mult p (d/p)*a (d/p)=mult q (d/q)*a (d/q) := by
    rw [←mult_eq,←mult_eq,h₀,h₁]
  have h₂ := Nat.mul_le_mul_right (d/p) (Nat.prime_of_mem_primeFactors hp).two_le
  rw [h₀] at h₂
  constructor
  · exact ratio_double (row_pos hp) (row_pos hq)
      (Nat.div_le_div_left ho.le (Nat.prime_of_mem_primeFactors hp).pos) le_rfl
      (pair_size (by omega) hp hq ho) (fun ⟨n,hn,hb⟩ => h.first ⟨n,hn.trans_le h₂,hb⟩)
      (h₀.trans h₁.symm) hh
  intro i hi hu
  by_contra! hb
  obtain ⟨n,_,_,hn,hn'⟩ := full_descent (by omega : 2500000<d) hp hq hi hu hb
  exact h.first ⟨n,hn,hn'⟩

theorem least_of_negation (h : ¬Claim) :
    ∃ d, 5000000<d ∧ Bad d ∧ ¬Earlier d ∧
      ∀ p∈d.primeFactors, ∀ q∈d.primeFactors, p<q →
        let A := mult p (d/p)*mult 2 (d/q)
        let D := mult q (d/q)*mult 2 (d/p)
        q^12*A^5 ≤ (2*p)^12*D^5 ∧ (∀ i, 0< i → 4^i*p≤q → 28^i*A<D) := by
  obtain ⟨d,hd⟩ := least_of_failure h
  exact ⟨d,hd.large,hd.bad,hd.first,fun _ hp _ hq ho => least_pair hd hp hq ho⟩

end A211384Edge18
#print axioms A211384Edge18.least_pair
#print axioms A211384Edge18.least_of_negation
