import A211384Bit19Lift
import A211384Dual18Both

/-!
# The two earlier triple charge tests are strictly obstructed
-/
namespace A211384Bit19
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy
open A211384Global A211384Edge A211384Prong A211384GreedyTable.Fifth
open A211384GrowthTriple A211384Short A211384EvenTriple A211384Jump17 Finset
open A211384Dual18 A211384Edge18
set_option maxHeartbeats 25000000
set_option maxRecDepth 48000
variable {N n p q r d u v z m x y t k C H i B : ℕ}

open A211384Short.Triple (singles singles_pos)

theorem weighted (hs : Six) (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hv : mult 2 (p*q*r)=2)
    (ha : a (p*q*r)=M (p*q*r)) (hk : k∣defect p q r) :
    2*p^2*singles p q r*k < a (p*q)*a (p*r)*g3 p q r := by
  have hd := A211384Short.Triple.eight hp hq hr
  have hm := defect_eq hp hq hr
  have hn := defect_pos hp hq hr
  have hsg := singles_pos hp.pos hq.pos hr.pos
  rw [mul_assoc p q r] at hd hv
  have hw := strict_row four hs (by omega) hv
    (Nat.mem_primeFactors.mpr ⟨hp,dvd_mul_right p (q*r),by omega⟩)
  rw [Nat.mul_div_cancel_left _ hp.pos] at hw
  have hu := Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_pos_right hw hsg) hn
  have h₀ := Nat.mul_le_mul_left (2*p^2*singles p q r) (Nat.le_of_dvd hn hk)
  suffices h : 2*p^2*singles p q r*k*a (q*r)<a (p*q)*a (p*r)*g3 p q r*a (q*r) from Nat.lt_of_mul_lt_mul_right h
  calc
    _ < mult p (q*r)*singles p q r*defect p q r*a (q*r) :=
      Nat.mul_lt_mul_of_pos_right (h₀.trans_lt hu) (pos _ (Nat.mul_pos hq.pos hr.pos))
    _ = mult p (q*r)*a (q*r)*singles p q r*defect p q r := by ring
    _ = termPairs p q r*g3 p q r := by
      rw [←mult_eq,←mul_assoc p,ha]
      exact hm
    _ = _ := by unfold termPairs A211384Short.Triple.pairs;ring


theorem charges (hs : Six) (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hv : mult 2 (p*q*r)=2) (ha : a (p*q*r)=M (p*q*r)) :
    2*p^2*singles p q r*A211384Dual18.charge p q r < a (p*q)*a (p*r)*g3 p q r ∧
    (3≤p → 3≤q → 3≤r → Ladder (q*r) (p*r) (p*q) →
      2*p^2*singles p q r*jointCharge p q r < a (p*q)*a (p*r)*g3 p q r) :=
  ⟨weighted hs hp hq hr hv ha (A211384Dual18.charge_dvd hp hq hr),
    fun h₁ h₂ h₃ hl => weighted hs hp hq hr hv ha (hl.joint hp hq hr h₁ h₂ h₃)⟩

end A211384Bit19
#print axioms A211384Bit19.weighted
#print axioms A211384Bit19.charges
