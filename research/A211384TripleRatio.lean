import A211384TripleTest
import A211384OddTripleJoint
import A211384GrowthTripleSmooth
import A211384ProngSharp

/-!
# Divisibility of the three pair terms after cancelling the singleton terms
-/
namespace A211384Short
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy
open A211384Global A211384Edge A211384Prong A211384GreedyTable.Fifth
set_option maxHeartbeats 5000000
set_option maxRecDepth 48000

namespace Triple
open A211384GrowthTriple A211384OddTriple

variable {p q r n : ℕ}

def singles (p q r : ℕ) := a p*a q*a r

def overlap (p q r : ℕ) := ((a p).gcd (a q)).gcd (a r)

def pairs (p q r : ℕ) := a (p*q)*a (p*r)*a (q*r)

theorem singles_pos (hp : 0<p) (hq : 0<q) (hr : 0<r) : 0<singles p q r :=
  Nat.mul_pos (Nat.mul_pos (pos _ hp) (pos _ hq)) (pos _ hr)

theorem overlap_pos (hp : 0<p) (q r : ℕ) : 0<overlap p q r :=
  Nat.gcd_pos_of_pos_left _ (Nat.gcd_pos_of_pos_left _ (pos _ hp))

theorem pairs_pos (hp : 0<p) (hq : 0<q) (hr : 0<r) : 0<pairs p q r :=
  Nat.mul_pos (Nat.mul_pos (pos _ (Nat.mul_pos hp hq)) (pos _ (Nat.mul_pos hp hr)))
    (pos _ (Nat.mul_pos hq hr))

theorem reserve (p q r : ℕ) :
    ((a p).gcd (a q)).lcm (a r) ∣ (a (p*r)).gcd (a (q*r)) :=
  Nat.lcm_dvd (Nat.dvd_gcd
    ((Nat.gcd_dvd_left ..).trans (term_dvd (dvd_mul_right ..)))
    ((Nat.gcd_dvd_right ..).trans (term_dvd (dvd_mul_right ..))))
    (Nat.dvd_gcd (term_dvd (dvd_mul_left ..)) (term_dvd (dvd_mul_left ..)))

theorem modulus_product (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) :
    M (p*q*r)*singles p q r ∣ pairs p q r*overlap p q r := by
  let L := (a (p*r)).lcm (a (q*r))
  let g := (a p).gcd (a q)
  have hd : part p q r * ((a p).lcm (a q)) ∣ a (p*q) := by
    have h := Nat.mul_dvd_mul_right (cost_dvd hp.pos hq.pos r) ((a p).lcm (a q))
    rw [expense, Nat.div_mul_cancel
      (Nat.lcm_dvd (term_dvd (dvd_mul_right ..)) (term_dvd (dvd_mul_left ..)))] at h
    exact h
  have hg : L * (g.lcm (a r)) ∣ a (p*r)*a (q*r) := by
    rw [← Nat.gcd_mul_lcm (a (p*r)) (a (q*r)),mul_comm L]
    exact Nat.mul_dvd_mul_right (reserve ..) L
  have hh := Nat.mul_dvd_mul_right (Nat.mul_dvd_mul hd hg) (overlap p q r)
  calc
    _ = (part p q r * L) * ((g * ((a p).lcm (a q))) * a r) := by
      rw [part_eq hp hq hr]
      unfold singles L g
      rw [Nat.gcd_mul_lcm]
    _ = part p q r * ((a p).lcm (a q)) * (L*(g.lcm (a r))) * overlap p q r := by
      unfold overlap
      change _ = _ * (g.gcd (a r))
      rw [show part p q r * ((a p).lcm (a q)) * (L*(g.lcm (a r))) * (g.gcd (a r)) =
        part p q r * ((a p).lcm (a q)) * L * ((g.gcd (a r)) * (g.lcm (a r))) by ring,
        Nat.gcd_mul_lcm g (a r)]
      ring
    _ ∣ a (p*q) * (a (p*r)*a (q*r)) * overlap p q r := hh
    _ = _ := by unfold pairs;ring

end Triple

end A211384Short
#print axioms A211384Short.Triple.modulus_product
