import A211384Dual18Sieve

/-!
# Doubling the singleton terms in the three-pair product

Every doubled singleton divides the two adjacent doubled pairs.
Charging all three simultaneously gives a second divisibility test
for the same defect, including the growth of the triple gcd.
-/
namespace A211384Dual18
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy
open A211384Global A211384Edge A211384Prong A211384GreedyTable.Fifth
open A211384GrowthTriple A211384Short A211384EvenTriple A211384Jump17 A211384Drop
set_option maxHeartbeats 3500000
set_option maxRecDepth 48000
variable {d p q r x y v t k m n : ℕ} {S : Finset ℕ}

open A211384Short.Triple (singles overlap singles_pos pairs_pos overlap_pos cancel_three)
abbrev g3 (x y v : ℕ) := ((a x).gcd (a y)).gcd (a v)
def gain3 (p q r : ℕ) := g3 (2*p) (2*q) (2*r) / g3 p q r

theorem gain3_eq (p q r : ℕ) : g3 p q r * gain3 p q r = g3 (2*p) (2*q) (2*r) := by
  apply Nat.mul_div_cancel'
  apply Nat.dvd_gcd
  · apply Nat.dvd_gcd
    · exact ((Nat.gcd_dvd_left ..).trans (Nat.gcd_dvd_left ..)).trans
        (term_dvd (dvd_mul_left ..))
    exact ((Nat.gcd_dvd_left ..).trans (Nat.gcd_dvd_right ..)).trans
      (term_dvd (dvd_mul_left ..))
  exact (Nat.gcd_dvd_right ..).trans (term_dvd (dvd_mul_left ..))

def twicePairs (p q r : ℕ) :=
  ((a (2*(p*r))).lcm (a (2*(q*r)))).lcm (a (2*(p*q)))

theorem lower_twice (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hf : k∣mult 2 (p*q)) (hg : k∣mult 2 (p*r)) (hh : k∣mult 2 (q*r)) :
    k * M (p*q*r) ∣ twicePairs p q r := by
  rw [A211384OddTriple.triple_lcm hp hq hr,←Nat.lcm_mul_left,←Nat.lcm_mul_left]
  unfold twicePairs
  rw [mult_eq 2 (p*r),mult_eq 2 (q*r),mult_eq 2 (p*q)]
  exact Nat.lcm_dvd
    (Nat.lcm_dvd ((Nat.mul_dvd_mul_right hg _).trans
      ((Nat.dvd_lcm_left ..).trans (Nat.dvd_lcm_left ..)))
      ((Nat.mul_dvd_mul_right hh _).trans ((Nat.dvd_lcm_right ..).trans (Nat.dvd_lcm_left ..))))
    ((Nat.mul_dvd_mul_right hf _).trans (Nat.dvd_lcm_right ..))

theorem doubled (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hk : k * M (p*q*r) ∣ twicePairs p q r) :
    k * (mult 2 p * mult 2 q * mult 2 r) ∣
      mult 2 (p*q) * mult 2 (p*r) * mult 2 (q*r) * gain3 p q r * defect p q r := by
  have hpos (u w : ℕ) (hu : u.Prime) (hw : w.Prime) : 0<a (2*(u*w)) :=
    pos _ (Nat.mul_pos (by decide) (Nat.mul_pos hu.pos hw.pos))
  have hdvd (u w : ℕ) : (a (2*u)).lcm (a (2*w)) ∣ a (2*(u*w)) := by
    apply Nat.lcm_dvd <;> apply term_dvd <;> apply Nat.mul_dvd_mul_left
    · exact dvd_mul_right ..
    exact dvd_mul_left ..
  have hb := cancel_three (hpos p r hp hr) (hpos q r hq hr) (hdvd p q) (hdvd p r) (hdvd q r)
  have hc := (Nat.mul_dvd_mul_right hk _).trans hb
  have hn := Nat.mul_le_mul (Nat.mul_le_mul hp.two_le hq.two_le) hr.two_le
  apply Nat.dvd_of_mul_dvd_mul_right (Nat.mul_pos
    (modulus_pos (by omega : 3≤p*q*r)) (singles_pos hp.pos hq.pos hr.pos))
  calc
    _ = k * M (p*q*r) * (a (2*p)*a (2*q)*a (2*r)) := by
      unfold singles
      rw [mult_eq,mult_eq,mult_eq]
      ring
    _ ∣ a (2*(p*q))*a (2*(p*r))*a (2*(q*r))*g3 (2*p) (2*q) (2*r) := hc
    _ = mult 2 (p*q) * mult 2 (p*r) * mult 2 (q*r) * gain3 p q r *
        (termPairs p q r*A211384Short.Triple.overlap p q r) := by
      rw [←gain3_eq,mult_eq 2 (p*q),mult_eq 2 (p*r),mult_eq 2 (q*r)]
      unfold termPairs A211384Short.Triple.pairs A211384Short.Triple.overlap g3
      ring
    _ = _ := by rw [←defect_eq hp hq hr];ring

end A211384Dual18
#print axioms A211384Dual18.doubled
