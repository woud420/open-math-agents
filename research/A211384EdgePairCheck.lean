import A211384EdgeExchange
import A211384GreedyOddMember

/-!
# Excluding smooth half-indices when 2m−1 is prime

A prime factor p of m must have a(2p) odd, 4∤a(4p) and 9∤a(4p).
Among primes through 772 only thirteen pass these tests. The product
of any two of those thirteen fails, with three exceptions.
-/

namespace A211384Edge
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy A211384Drop
open A211384GreedyTable.Fifth
set_option maxHeartbeats 30000000
set_option maxRecDepth 48000

def candidates : List ℕ := [61,181,271,317,373,457,557,563,577,641,643,647,673]

def factor_passes (s : ℕ) := table5 (2*s)%2!=0 && table5 (4*s)%4!=0 && table5 (4*s)%9!=0

theorem small_primes : ∀ i : Fin 773, i.val.Prime → factor_passes i.val=true → i.val∈candidates :=
  by decide +kernel

theorem small_products : (candidates.all fun p => candidates.all fun q =>
    !factor_passes (p*q) || p*q==295679 || p*q==324851 || p*q==358151)=true := by decide +kernel

#print axioms small_primes
#print axioms small_products
end A211384Edge
