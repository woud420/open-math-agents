import A211384TripleTight
import A211384EdgeSemiGcd

/-!
# The independent pair contributions in the equality case
-/
namespace A211384Short
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy
open A211384Global A211384Edge A211384Prong A211384GreedyTable.Fifth
set_option maxHeartbeats 5000000
set_option maxRecDepth 48000

namespace Triple
open A211384GrowthTriple

variable {p q r : ℕ}

theorem expense_eq (hp : 0<p) (hq : 0<q) :
    (a p).lcm (a q) * expense p q = a (p*q) := by
  have _ := Nat.mul_pos hp hq
  exact Nat.mul_div_cancel'
    (Nat.lcm_dvd (term_dvd (dvd_mul_right ..)) (term_dvd (dvd_mul_left ..)))

theorem Tight.no_overlap (h : Tight p q r) (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) :
    (a (p*q)).gcd ((a (p*r)).lcm (a (q*r))) = (a p).lcm (a q) := by
  apply Nat.eq_of_mul_eq_mul_right (show 0 < expense p q from
    (cost_pos hp.pos hq.pos r).trans_le (cost_le hp.pos hq.pos r))
  rw [expense_eq hp.pos hq.pos,← (h.paid hp hq hr).2]
  exact Nat.mul_div_cancel' (Nat.gcd_dvd_left ..)

theorem Tight.independent (h : Tight p q r) (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) :
    (expense p q).Coprime (expense q r) := by
  let d := (expense p q).gcd (expense q r)
  let P := (a p).lcm (a q)
  let Q := (a q).lcm (a r)
  have hl : (a (p*q)).gcd (a (q*r)) ∣ P := by
    unfold P
    rw [←h.no_overlap hp hq hr]
    exact Nat.dvd_gcd (Nat.gcd_dvd_left ..) ((Nat.gcd_dvd_right ..).trans (Nat.dvd_lcm_right ..))
  have hu : (a (p*q)).gcd (a (q*r)) ∣ Q := by
    unfold Q
    rw [←h.rotate.no_overlap hq hr hp,mul_comm p q]
    exact Nat.dvd_gcd (Nat.gcd_dvd_right ..) ((Nat.gcd_dvd_left ..).trans (Nat.dvd_lcm_left ..))
  have hh : d * P.gcd Q ∣ (a (p*q)).gcd (a (q*r)) := by
    rw [←expense_eq hp.pos hq.pos,←expense_eq hq.pos hr.pos, mul_comm d]
    exact Nat.dvd_gcd (Nat.mul_dvd_mul (Nat.gcd_dvd_left ..) (Nat.gcd_dvd_left ..))
      (Nat.mul_dvd_mul (Nat.gcd_dvd_right ..) (Nat.gcd_dvd_right ..))
  have hz : 0<P.gcd Q := Nat.gcd_pos_of_pos_left _ (Nat.lcm_pos (pos _ hp.pos) (pos _ hq.pos))
  have hn : d*P.gcd Q ∣ 1*P.gcd Q := by
    rw [one_mul]
    exact hh.trans (Nat.dvd_gcd hl hu)
  exact Nat.eq_one_of_dvd_one (Nat.dvd_of_mul_dvd_mul_right hz hn)

end Triple

end A211384Short
#print axioms A211384Short.Triple.Tight.no_overlap
#print axioms A211384Short.Triple.Tight.independent
