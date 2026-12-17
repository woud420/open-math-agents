import A211384Bit19Scanned
import A211384Bit19Cover

/-!
# Unconditional classification of both prime-pair descent conditions
-/
namespace A211384Bit19
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy
open A211384Global A211384Edge A211384Prong A211384GreedyTable.Fifth
open A211384GrowthTriple A211384Short A211384EvenTriple A211384Jump17 Finset
open A211384Dual18 A211384Edge18
set_option maxHeartbeats 25000000
set_option maxRecDepth 48000
variable {N n p q r d u v z m x y t k C H i B : ℕ}

theorem verified_sweep : Sweep :=
  ⟨range_15,range_100,range_108,range_151,range_292,range_2839⟩

theorem supply32 (hm : 2^128 ≤ m) (hk : k≤100001) :
    ∃ f : Fin k ↪o ℕ, ∀ i, (f i).Prime ∧ m<f i ∧ 3*f i<4*m ∧ f i%32=11 :=
  supply verified_sweep hm hk

theorem four : Four := four_of_sweep verified_sweep

theorem thirty (hm : 10≤ m) : 30*a m≤a (4*m) := four_start four hm

theorem sharp_pair (hp : p∈d.primeFactors) (hq : q∈d.primeFactors) (ho : p<q) :
    let A := mult p (d/p)*mult 2 (d/q)
    let D := mult q (d/q)*mult 2 (d/p)
    q^49*A^20 ≤ (2*p)^49*D^20 := stronger four hp hq ho

theorem classification (hp : p∈d.primeFactors) (hq : q∈d.primeFactors)
    (ho : p<q) : Fires d p q ↔ d=39 ∧ p=3 ∧ q=13 :=
  classify four hp hq ho

def HasPair (d : ℕ) := ∃ p∈d.primeFactors, ∃ q∈d.primeFactors, p<q ∧ Fires d p q

theorem all_indices : HasPair d ↔ d=39 := by
  constructor
  · rintro ⟨p,hp,q,hq,ho,h⟩
    exact ((classification hp hq ho).mp h).1
  rintro rfl
  exact ⟨3,Nat.mem_primeFactors.mpr (by decide),13,Nat.mem_primeFactors.mpr (by decide),
    by decide,fires39⟩

theorem no_bad_pair (hd : Bad d) : ¬HasPair d := by
  intro h
  have := all_indices.mp h
  exact A211384GreedyTable.Fifth.bounded d (by omega) hd

theorem equiv_claim : (∀ d, Bad d → HasPair d) ↔ Claim := by
  rw [iff_no_bad]
  exact ⟨fun h d hd => no_bad_pair hd (h d hd),fun h d hd => (h d hd).elim⟩

theorem no_gain_test (hd : 7≤d) (hv : mult 2 d=2)
    (hp : p∈d.primeFactors) (hq : q∈d.primeFactors) :
    (max p q)^12 * gain (d/p) (d/q)^5 ≤ 2^17*unionRows d p q^5 :=
  earlier_test_blocked four hd hv hp hq

end A211384Bit19
#print axioms A211384Bit19.supply32
#print axioms A211384Bit19.four
#print axioms A211384Bit19.thirty
#print axioms A211384Bit19.sharp_pair
#print axioms A211384Bit19.classification
#print axioms A211384Bit19.all_indices
#print axioms A211384Bit19.no_bad_pair
#print axioms A211384Bit19.equiv_claim
#print axioms A211384Bit19.no_gain_test
