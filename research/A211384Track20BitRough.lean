import A211384Track20BitScan

/-!
# Small odd prime divisors are impossible at a prime binary exponent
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
theorem rough_index (hu : Bad n) (hs : a (n-1)=2^k) (hk : k.Prime)
    (he : 2∣n) (hq : q.Prime) (hq' : q≠2) (hd : q∣n) : 8001<q := by
  have h₁ : ¬2∣q := fun h => hq' ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hq).mp h).symm
  have h₂ := hq.two_le
  by_contra! hh
  let i : Fin 4000 := ⟨(q-3)/2,by omega⟩
  exact row_check (i:=i.val) (by omega) (row_first i) hu hs hk he hq
    (by dsimp [i]; omega) hd

theorem rough_half (hu : Bad (2*d)) (hs : a (2*d-1)=2^k) (hk : k.Prime) :
    d.Prime ∨ 8001^2<d := by
  have hd : 26≤d := by by_contra! h;exact bounded _ (by omega) hu
  have h₀ : ¬2∣d := by
    intro h
    have h₁ : a 4∣a (2*d) := term_dvd (Nat.mul_dvd_mul_left 2 h)
    rw [show a 4=6 by decide,hu.2.2.2.2,hs] at h₁
    have : 2∣2^k := dvd_pow_self _ hk.ne_zero
    omega
  by_cases h : d.Prime
  · exact Or.inl h
  have h₁ := Nat.minFac_dvd d
  have h₂ := rough_index hu hs hk (dvd_mul_right ..) (Nat.minFac_prime (by omega : d≠1))
    (by intro he; rw [he] at h₁; contradiction) (h₁.trans (dvd_mul_left ..))
  exact Or.inr ((Nat.pow_lt_pow_left h₂ (by decide : 2≠0)).trans_le
    (Nat.minFac_sq_le_self (by omega) h))

end A211384Track20
#print axioms A211384Track20.rough_index
#print axioms A211384Track20.rough_half
