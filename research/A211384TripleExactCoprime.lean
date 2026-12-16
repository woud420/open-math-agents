import A211384TripleExactProduct

/-!
# Coprimality with the opposite row without equality assumptions
-/
namespace A211384Short
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy
open A211384Global A211384Edge A211384Prong A211384GreedyTable.Fifth
set_option maxHeartbeats 5000000
set_option maxRecDepth 48000

namespace Triple
open A211384GrowthTriple
variable {p q r : ℕ}

theorem opposite (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hv : mult 2 (p*q*r)=2) (hw : 2 < mult 2 (p*q*r-1)) (i : ℕ) :
    (cost p q r).Coprime (lowerTerms r (p*q) i) := by
  have hn := eight hp hq hr
  have hm := modulus_pos (by omega : 3≤p*q*r)
  have hz : M (p*q*r)=a (p*q)*lowerTerms r (p*q) i := by
    rw [mul_comm (p*q) r] at hn hv hw ⊢
    exact lower_exact hr hn hv hw i
  let g := (cost p q r).gcd (lowerTerms r (p*q) i)
  have hd : g*M (p*q*r) ∣ M (p*q*r) := by
    conv_lhs => rw [A211384OddTriple.triple_lcm hp hq hr,←Nat.lcm_mul_left]
    apply Nat.lcm_dvd
    · rw [A211384OddTriple.part_eq hp hq hr]
      exact Nat.mul_dvd_mul_right (Nat.gcd_dvd_left ..) _
    rw [hz,mul_comm (a (p*q))]
    exact Nat.mul_dvd_mul_right (Nat.gcd_dvd_right ..) _
  exact Nat.eq_one_of_dvd_one (Nat.dvd_of_mul_dvd_mul_right hm (by rwa [one_mul]))

theorem opposite_doubling (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hv : mult 2 (p*q*r)=2) (hw : 2 < mult 2 (p*q*r-1)) :
    (cost p q r).Coprime (missing (mult 2 (p*q)) 4) := by
  have hn := eight hp hq hr
  have hd := local_drop hp hq hr hv hw r (Nat.mem_primeFactors.mpr
    ⟨hr,dvd_mul_left ..,by omega⟩)
  have hh : M (p*q*r)=a (p*q)*lowerTerms r (p*q) 0 := by
    rw [mul_comm (p*q) r] at hn hv hw ⊢
    exact lower_exact hr hn hv hw 0
  rw [Nat.mul_div_cancel _ hr.pos,mult_eq,hh,mul_left_comm 4,mul_comm (mult 2 (p*q))] at hd
  apply (opposite hp hq hr hv hw 0).of_dvd_right
  apply (lift_iff (show 0 < mult 2 (p*q) from
    lt_of_lt_of_le (by decide : 0<2) (mult_lower (Nat.mul_pos hp.pos hq.pos) 2))).mp
  exact Nat.dvd_of_mul_dvd_mul_left (pos _ (Nat.mul_pos hp.pos hq.pos)) hd

theorem expense_left (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hv : mult 2 (p*q*r)=2) (hw : 2 < mult 2 (p*q*r-1)) (i : ℕ) :
    cost p q r ∣ missing (expense p q) (missing (mult 2 (p*q)) 4 ^ i) := by
  apply ((opposite_doubling hp hq hr hv hw).pow_right i).dvd_of_dvd_mul_left
  exact (cost_dvd hp.pos hq.pos r).trans ((lift_iff
    (show 0<expense p q from (cost_pos hp.pos hq.pos r).trans_le (cost_le hp.pos hq.pos r))).mpr (dvd_refl _))

end Triple

end A211384Short
#print axioms A211384Short.Triple.opposite
#print axioms A211384Short.Triple.opposite_doubling
#print axioms A211384Short.Triple.expense_left
