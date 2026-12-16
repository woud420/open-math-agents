import A211384GrowthTripleHighUniform

/-!
# The two smaller prime factors are constrained by the cost
-/
namespace A211384GrowthTriple
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy
open A211384Global A211384Edge A211384Prong A211384Tri A211384GreedyTable.Fifth
set_option maxHeartbeats 6000000
set_option maxRecDepth 48000
variable {N n p q r d u v z m x y l : ℕ}

open A211384Short.Triple
variable {k t s : ℕ}

set_option maxHeartbeats 50000000 in
private theorem size_certificate : ∀ i : Fin 54, ∀ j : Fin 198,
    i.val.Prime → j.val.Prime → i.val < j.val → i.val * j.val < 2839 →
      tableExpense i.val j.val ≤ 2^41 := by decide +kernel

theorem expense_bound (hp : p.Prime) (hq : q.Prime) (ho : p<q)
    (hs : p*q<2839) : expense p q ≤ 2^41 := by
  have hp' : p<54 := by
    by_contra! h
    have := Nat.mul_le_mul h (show 54≤q by omega)
    omega
  by_cases he : q<198
  · rw [←tableExpense_ok hp.pos hq.pos (by omega)]
    exact size_certificate ⟨p,hp'⟩ ⟨q,he⟩ hp hq ho hs
  have hm : a 2838 ≤ 2^41*a 198 := by
    rw [←table_eq _ (by decide) (by decide),←table_eq 198 (by decide) (by decide)]
    decide +kernel
  apply Nat.le_of_mul_le_mul_right _ (Nat.lcm_pos (pos _ hp.pos) (pos _ hq.pos))
  rw [mul_comm (expense p q)]
  have ht : (a p).lcm (a q)*expense p q = a (p*q) :=
    Nat.mul_div_cancel' (Nat.lcm_dvd (term_dvd (dvd_mul_right ..)) (term_dvd (dvd_mul_left ..)))
  rw [ht]
  exact (increasing.monotone (show p*q≤2838 by omega)).trans (hm.trans
    (Nat.mul_le_mul_left _ ((increasing.monotone (by omega : 198≤q)).trans
      (Nat.le_of_dvd (Nat.lcm_pos (pos _ hp.pos) (pos _ hq.pos)) (Nat.dvd_lcm_right ..)))))

theorem pair_size (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (ho : p<q)
    (hv : mult 2 (p*q*r)=2) (he : ¬Decrease (2*(p*q*r))) : 2839 ≤ p*q := by
  have h₀ := uniform_cost hp hq hr ho hv he
  have h₁ := common_pos hp.pos q hr.pos
  have h₂ := cost_le hp.pos hq.pos r
  by_contra! hs
  have h₃ := expense_bound hp hq ho hs
  omega

end A211384GrowthTriple
#print axioms A211384GrowthTriple.pair_size
