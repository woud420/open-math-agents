import A211384GrowthTripleHighWideSize
import A211384TripleHighBand

/-!
# Every pair of primes has product at least 7849
-/
namespace A211384GrowthTriple
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy
open A211384Global A211384Edge A211384Prong A211384Tri A211384GreedyTable.Fifth
set_option maxHeartbeats 6000000
set_option maxRecDepth 48000
variable {N n p q r d u v z m x y l : ℕ}

open A211384Short.Triple
variable {k t s : ℕ}

theorem all_pair_size (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (ho : p<q)
    (hv : mult 2 (p*q*r)=2) (he : ¬Decrease (2*(p*q*r))) : 7849 ≤ p*q := by
  by_cases h : 5≤p
  · exact wide_pair_size hp hq hr ho h hv he
  have hb := exclude_bands hp hq hr ho hv he
  have hl : p≠4 := by rintro rfl;revert hp;decide
  by_contra! hs
  apply hb
  rcases (show p=2 ∨ p=3 by have := hp.two_le;omega) with rfl|rfl
  · exact .inl ⟨rfl,by omega⟩
  exact .inr (.inl ⟨rfl,by omega⟩)

theorem middle_size (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (ho : p<q)
    (hv : mult 2 (p*q*r)=2) (he : ¬Decrease (2*(p*q*r))) : 97 ≤ q := by
  have h := all_pair_size hp hq hr ho hv he
  have h₀ : 89 < q := by
    by_contra! h₁
    have h₂ := Nat.mul_le_mul (show p≤88 by omega) h₁
    omega
  by_contra! h₁
  interval_cases q <;> revert hq <;> decide

end A211384GrowthTriple
#print axioms A211384GrowthTriple.all_pair_size
#print axioms A211384GrowthTriple.middle_size
