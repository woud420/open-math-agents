import A211384TripleSplitLarge
import A211384TripleCharge
import A211384GrowthTripleMain

/-!
# The factors common to two recovered rows are pairwise coprime
-/
namespace A211384Short
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy
open A211384Global A211384Edge A211384Prong A211384GreedyTable.Fifth
set_option maxHeartbeats 5000000
set_option maxRecDepth 48000

namespace Triple
open A211384GrowthTriple
variable {p q r d i j k : ℕ}

theorem gcd_rows (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hv : mult 2 (p*q*r)=2) (hw : 2 < mult 2 (p*q*r-1)) (i j : ℕ) :
    (lowerTerms p (q*r) i).gcd (lowerTerms q (p*r) j) = cost p q r := by
  let X := lowerTerms p (q*r) i
  let Y := lowerTerms q (p*r) j
  have hn := eight hp hq hr
  have hx : M (p*q*r) = a (q*r) * X := by
    rw [mul_assoc] at hn hv hw ⊢
    exact lower_exact hp hn hv hw i
  have hy : M (p*q*r) = a (p*r) * Y := by
    rw [mul_comm p q,mul_assoc] at hn hv hw ⊢
    exact lower_exact hq hn hv hw j
  have hc : M (p*q*r)=cost p q r*((a (p*r)).lcm (a (q*r))) :=
    A211384OddTriple.part_eq hp hq hr
  apply Nat.dvd_antisymm
  · apply Nat.dvd_of_mul_dvd_mul_right
      (Nat.lcm_pos (pos _ (Nat.mul_pos hp.pos hr.pos)) (pos _ (Nat.mul_pos hq.pos hr.pos)))
    rw [←hc,←Nat.lcm_mul_left]
    apply Nat.lcm_dvd
    · rw [hy,mul_comm (a (p*r))]
      exact Nat.mul_dvd_mul_right (Nat.gcd_dvd_right ..) _
    rw [hx,mul_comm (a (q*r))]
    exact Nat.mul_dvd_mul_right (Nat.gcd_dvd_left ..) _
  apply Nat.dvd_gcd
  · apply Nat.dvd_of_mul_dvd_mul_right (pos _ (Nat.mul_pos hq.pos hr.pos))
    rw [mul_comm (lowerTerms p (q*r) i),←hx,hc]
    exact Nat.mul_dvd_mul_left _ (Nat.dvd_lcm_right ..)
  apply Nat.dvd_of_mul_dvd_mul_right (pos _ (Nat.mul_pos hp.pos hr.pos))
  rw [mul_comm (lowerTerms q (p*r) j),←hy,hc]
  exact Nat.mul_dvd_mul_left _ (Nat.dvd_lcm_left ..)

theorem cost_coprime (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) :
    (cost p q r).Coprime (cost p r q) := by
  have hc : M (p*q*r)=cost p q r*((a (p*r)).lcm (a (q*r))) :=
    A211384OddTriple.part_eq hp hq hr
  have ht : M (p*r*q)=cost p r q*((a (p*q)).lcm (a (r*q))) :=
    A211384OddTriple.part_eq hp hr hq
  rw [mul_right_comm p r q] at ht
  let g := (cost p q r).gcd (cost p r q)
  have h : g*M (p*q*r) ∣ M (p*q*r) := by
    conv_lhs => rw [A211384OddTriple.triple_lcm hp hq hr,←Nat.lcm_mul_left]
    apply Nat.lcm_dvd
    · rw [hc]
      exact Nat.mul_dvd_mul_right (Nat.gcd_dvd_left ..) _
    rw [ht]
    exact Nat.mul_dvd_mul (Nat.gcd_dvd_right ..) (Nat.dvd_lcm_left ..)
  have hn := eight hp hq hr
  exact Nat.eq_one_of_dvd_one (Nat.dvd_of_mul_dvd_mul_right
    (modulus_pos (by omega : 3≤p*q*r)) (by rwa [one_mul]))

end Triple

end A211384Short
#print axioms A211384Short.Triple.gcd_rows
#print axioms A211384Short.Triple.cost_coprime
