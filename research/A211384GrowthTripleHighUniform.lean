import A211384GrowthTripleHighSmall

/-!
# Every pair of distinct primes pays more than two to the forty-first power
-/
namespace A211384GrowthTriple
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy
open A211384Global A211384Edge A211384Prong A211384Tri A211384GreedyTable.Fifth
set_option maxHeartbeats 6000000
set_option maxRecDepth 48000
variable {N n p q r d u v z m x y l : ℕ}

open A211384Short.Triple
variable {k t s : ℕ}

set_option maxHeartbeats 40000000 in
private theorem even_small_cost : ∀ j : Fin 514,
    64≤j.val → j.val.Prime → tableExpense 2 j.val ≤ 2^17 := by decide +kernel

theorem even_large_q (hq : q.Prime) (hr : r.Prime) (ho : 2<q)
    (hv : mult 2 (2*q*r)=2) (he : ¬Decrease (2*(2*q*r))) : 514≤q := by
  by_contra! hu
  have h₀ := tableExpense_ok (show 0<2 by decide) hq.pos (by omega)
  by_cases hh : q<64
  · have h₁ := minimal_expense Nat.prime_two hq hr ho hv he
    rw [←h₀] at h₁
    exact h₁.not_gt (even_certificate ⟨q,hh⟩ hq)
  have h₁ := high_cost Nat.prime_two hq hr (by omega) hv he
  have h₂ := common_pos (show 0<2 by decide) q hr.pos
  have h₃ := cost_le (show 0<2 by decide) hq.pos r
  rw [←h₀] at h₃
  have h₄ : tableExpense 2 q ≤ 2^17 := even_small_cost ⟨q,hu⟩ (by exact Nat.le_of_not_gt hh) hq
  omega

theorem uniform_cost (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hpq : p<q)
    (hv : mult 2 (p*q*r)=2) (he : ¬Decrease (2*(p*q*r))) :
    2^41 * common p q r < cost p q r := by
  by_cases ho : 2∣p
  · have hp' := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp ho
    subst p
    exact strong_cost Nat.prime_two hq hr (even_large_q hq hr hpq hv he) hv he
  exact small_odd_cost hp hq hr hpq ho hv he

theorem uniform_gcd (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (ho : p<q)
    (hv : mult 2 (p*q*r)=2) (he : ¬Decrease (2*(p*q*r))) (i j : ℕ) :
    2^41 * common p q r < (A211384Short.lowerTerms p (q*r) i).gcd
      (A211384Short.lowerTerms q (p*r) j) := by
  have hn := low_double ((show 7≤8 by decide).trans (eight hp hq hr)) hv
  have hw := double_floor (small he) (show 500≤p*q*r-1 by omega) (by omega)
  rw [gcd_rows hp hq hr hv (by omega)]
  exact uniform_cost hp hq hr ho hv he

end A211384GrowthTriple
#print axioms A211384GrowthTriple.even_large_q
#print axioms A211384GrowthTriple.uniform_cost
#print axioms A211384GrowthTriple.uniform_gcd
