import A211384Dual18Doubled
import A211384Dual18Anchor

/-!
# A descent test charging the three singleton doubling quotients together
-/
namespace A211384Dual18
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy
open A211384Global A211384Edge A211384Prong A211384GreedyTable.Fifth
open A211384GrowthTriple A211384Short A211384EvenTriple A211384Jump17 A211384Drop
set_option maxHeartbeats 3500000
set_option maxRecDepth 48000
variable {d p q r x y v t k m n : ℕ} {S : Finset ℕ}

open A211384Short.Triple (singles singles_pos overlap_pos)

def charge (p q r : ℕ) :=
  missing (mult 2 p * mult 2 q * mult 2 r)
    (mult 2 (p*q) * mult 2 (p*r) * mult 2 (q*r) * gain3 p q r)

theorem charge_dvd (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) :
    charge p q r ∣ defect p q r := by
  have hd := doubled hp hq hr (k:=1) (lower_twice hp hq hr (one_dvd _) (one_dvd _) (one_dvd _))
  rw [one_mul] at hd
  have hpos (x : ℕ) (hx : x.Prime) : 0< mult 2 x :=
    (by decide : 0<2).trans_le (mult_lower hx.pos 2)
  exact (lift_iff (Nat.mul_pos (Nat.mul_pos (hpos p hp) (hpos q hq)) (hpos r hr))).mp hd

theorem weighted_necessary (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hv : mult 2 (p*q*r)=2) (he : ¬Earlier (2*(p*q*r)))
    (ha : a (p*q*r)=M (p*q*r)) (hk : k∣defect p q r) :
    2*p^2*singles p q r*k < a (p*q)*a (p*r)*g3 p q r := by
  have hd := A211384Short.Triple.eight hp hq hr
  have hm := defect_eq hp hq hr
  have hn := defect_pos hp hq hr
  have hs := singles_pos hp.pos hq.pos hr.pos
  rw [mul_assoc p q r] at hd hv he
  have hw := every_prime hp (by omega) hv he
  have hu := Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_pos_right hw hs) hn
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

theorem weighted_descent (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hv : mult 2 (p*q*r)=2) (ha : a (p*q*r)=M (p*q*r))
    (h : a (p*q)*a (p*r)*g3 p q r ≤ 2*p^2*singles p q r*charge p q r) :
    Earlier (2*(p*q*r)) :=
  Classical.byContradiction fun he => h.not_gt (weighted_necessary hp hq hr hv he ha (charge_dvd hp hq hr))

end A211384Dual18
#print axioms A211384Dual18.weighted_descent
