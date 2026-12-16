import A211384TripleHighDescent
import A211384GrowthTripleHighBoost

/-!
# A uniform size obstruction and the stronger quadratic comparison
-/
namespace A211384Short
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy
open A211384Global A211384Edge A211384Prong A211384GreedyTable.Fifth
set_option maxHeartbeats 5000000
set_option maxRecDepth 48000

namespace Triple
open A211384GrowthTriple

variable {p q r : ℕ}

theorem wide_row (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (ho : p<q) (ho' : p<r)
    (hp' : 5≤p) (hv : mult 2 (p*q*r)=2) (he : ¬Decrease (2*(p*q*r))) (i : ℕ) :
    2^126 * (common p q r * common p r q) * excess p q r < lowerTerms p (q*r) i := by
  have hn := low_double ((show 7≤8 by decide).trans (eight hp hq hr)) hv
  have hw := double_floor (small he) (show 500≤p*q*r-1 by omega) (by omega)
  rw [exact_product hp hq hr hv (by omega)]
  have h₁ := wide_cost hp hq hr ho hp' hv he
  rw [mul_right_comm p q r] at hv he
  have h₂ := wide_cost hp hr hq ho' hp' hv he
  have hx : 0<excess p q r := missing_pos _ (Nat.gcd_pos_of_pos_left _
    (pos _ (Nat.mul_pos hp.pos hq.pos)))
  apply Nat.mul_lt_mul_of_pos_right _ hx
  rw [show (2:ℕ)^126=2^63*2^63 by decide,mul_mul_mul_comm]
  exact Nat.mul_lt_mul_of_lt_of_lt h₁ h₂

theorem pair_floor (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (ho : p<q)
    (hv : mult 2 (p*q*r)=2) (he : ¬Decrease (2*(p*q*r))) : 5322≤p*q := by
  have hb := exclude_bands hp hq hr ho hv he
  unfold short_pair at hb
  by_cases ht : p<5
  · have := hp.two_le
    interval_cases p <;> first | omega | (exfalso; revert hp; decide)
  have hh := wide_cost hp hq hr ho (by omega) hv he
  have := common_pos hp.pos q hr.pos
  have hx := cost_le hp.pos hq.pos r
  have hd : 2^63*a q < a (p*q) := by
    rw [←expense_eq hp.pos hq.pos,mul_comm _ (expense p q)]
    exact (Nat.mul_lt_mul_of_pos_right (by omega : 2^63 < expense p q) (pos _ hq.pos)).trans_le
      (Nat.mul_le_mul_left _ (Nat.le_of_dvd (Nat.lcm_pos (pos _ hp.pos) (pos _ hq.pos)) (Nat.dvd_lcm_right ..)))
  have hm : a 5321 ≤ 2^63*a 70 := by
    rw [←table_eq _ (by decide) (by decide),←table_eq 70 (by decide) (by decide)]
    decide +kernel
  by_contra! hs
  by_cases h : 70≤q
  · exact hd.not_ge ((increasing.monotone (show p*q≤5321 by omega)).trans
      (hm.trans (Nat.mul_le_mul_left _ (increasing.monotone h))))
  have hd' : a 4761 ≤ 2^63*a 53 := by
    rw [←table_eq _ (by decide) (by decide),←table_eq 53 (by decide) (by decide)]
    decide +kernel
  have hq' : 53≤q := by
    by_contra! h'
    have hu := pair_size hp hq hr ho hv he
    have := Nat.mul_le_mul (show p≤52 by omega) (show q≤52 by omega)
    omega
  exact hd.not_ge ((increasing.monotone (Nat.mul_le_mul (show p≤69 by omega)
    (show q≤69 by omega))).trans (hd'.trans (Nat.mul_le_mul_left _ (increasing.monotone hq'))))

end Triple

end A211384Short
#print axioms A211384Short.Triple.wide_row
#print axioms A211384Short.Triple.pair_floor
