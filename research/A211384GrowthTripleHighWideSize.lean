import A211384GrowthTripleHighBoost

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

set_option maxHeartbeats 80000000 in
private theorem wide_size_certificate : ∀ i : Fin 89, ∀ j : Fin 390,
    i.val.Prime → j.val.Prime → i.val < j.val → i.val * j.val < 7849 →
      tableExpense i.val j.val ≤ 2^63 := by decide +kernel

theorem wide_expense_bound (hp : p.Prime) (hq : q.Prime) (ho : p<q)
    (hs : p*q<7849) : expense p q ≤ 2^63 := by
  have hp' : p<89 := by
    by_contra! h
    have := Nat.mul_le_mul h (show 89≤q by omega)
    omega
  by_cases he : q<390
  · rw [←tableExpense_ok hp.pos hq.pos (by omega)]
    exact wide_size_certificate ⟨p,hp'⟩ ⟨q,he⟩ hp hq ho hs
  have hm : a 7848 ≤ 2^63*a 390 := by
    rw [←table_eq _ (by decide) (by decide),←table_eq 390 (by decide) (by decide)]
    decide +kernel
  apply Nat.le_of_mul_le_mul_right _ (Nat.lcm_pos (pos _ hp.pos) (pos _ hq.pos))
  rw [mul_comm (expense p q)]
  have ht : (a p).lcm (a q)*expense p q = a (p*q) :=
    Nat.mul_div_cancel' (Nat.lcm_dvd (term_dvd (dvd_mul_right ..)) (term_dvd (dvd_mul_left ..)))
  rw [ht]
  exact (increasing.monotone (show p*q≤7848 by omega)).trans (hm.trans
    (Nat.mul_le_mul_left _ ((increasing.monotone (by omega : 390≤q)).trans
      (Nat.le_of_dvd (Nat.lcm_pos (pos _ hp.pos) (pos _ hq.pos)) (Nat.dvd_lcm_right ..)))))

theorem wide_pair_size (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (ho : p<q)
    (hp' : 5≤p) (hv : mult 2 (p*q*r)=2) (he : ¬Decrease (2*(p*q*r))) : 7849 ≤ p*q := by
  have h₀ := wide_cost hp hq hr ho hp' hv he
  have h₁ := common_pos hp.pos q hr.pos
  have h₂ := cost_le hp.pos hq.pos r
  by_contra! hs
  have h₃ := wide_expense_bound hp hq ho hs
  omega

end A211384GrowthTriple
#print axioms A211384GrowthTriple.wide_pair_size
