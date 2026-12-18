import A211384Track21GcdBound

/-!
# Cancelling the earlier lcm from the two common factors
-/
namespace A211384Track20
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy
open A211384Global A211384Edge A211384Prong A211384GreedyTable.Fifth
open A211384GrowthTriple A211384Short A211384EvenTriple A211384Jump17
open A211384Dual18 A211384Edge18 A211384Bit19
set_option maxHeartbeats 18000000
set_option maxRecDepth 48000
variable {p q r z t k x y n : ℕ}

def sideCommon (p q r t : ℕ) :=
  (factorG r q (p*t)*a (p*t)).lcm (factorG r p (q*t)*a (q*t))

def reducedSide (p q r t : ℕ) :=
  (missing (factorG r q (p*t)) (missing (a (q*t)) (a (p*t)))).lcm
    (missing (factorG r p (q*t)) (missing (a (p*t)) (a (q*t))))

theorem pairBase_missing (hx : 0<x) :
    missing x y * y = x.lcm y := by
  apply Nat.eq_of_mul_eq_mul_left (Nat.gcd_pos_of_pos_left y hx)
  rw [Nat.gcd_mul_lcm,←mul_assoc,missing,Nat.mul_div_cancel' (Nat.gcd_dvd_left ..)]

theorem side_row (hx : 0<x) (hy : 0<y) {g : ℕ} (hg : 0<g) :
    g*x ∣ x.lcm y*k ↔ missing g (missing y x)∣k := by
  rw [Nat.lcm_comm,←pairBase_missing hy,mul_right_comm,Nat.mul_dvd_mul_iff_right hx,
    lift_iff hg]

theorem reducedSide_iff (hp : 0<p) (hq : 0<q) (hr : 0<r) (ht : 0<t) :
    sideCommon p q r t ∣ pairBase p q t*k ↔ reducedSide p q r t∣k := by
  have ha := pos _ (Nat.mul_pos hp ht)
  have hb := pos _ (Nat.mul_pos hq ht)
  unfold sideCommon pairBase reducedSide
  rw [Nat.lcm_dvd_iff,Nat.lcm_dvd_iff,side_row ha hb
    (pair_gcd_pos hr hq (Nat.mul_pos hp ht)),Nat.lcm_comm (a (p*t)),
    side_row hb ha (pair_gcd_pos hr hp (Nat.mul_pos hq ht))]

theorem reducedSide_eq (hp : 0<p) (hq : 0<q) (hr : 0<r) (ht : 0<t) :
    pairBase p q t*reducedSide p q r t=sideCommon p q r t := by
  have hd : pairBase p q t∣sideCommon p q r t := Nat.lcm_dvd
    ((dvd_mul_left ..).trans (Nat.dvd_lcm_left ..))
    ((dvd_mul_left ..).trans (Nat.dvd_lcm_right ..))
  apply Nat.dvd_antisymm
  · obtain ⟨k,hk⟩ := hd
    rw [hk]
    exact Nat.mul_dvd_mul_left _ ((reducedSide_iff hp hq hr ht).mp (by rw [hk]))
  exact (reducedSide_iff hp hq hr ht).mpr (dvd_refl _)

theorem reducedSide_dvd (hp : 0<p) (hq : 0<q) (hr : 0<r) (ht : 0<t) :
    reducedSide p q r t ∣ sideG p q r t := by
  apply (reducedSide_iff hp hq hr ht).mp
  rw [mul_comm]
  have hd := sideG_dvd hp hq hr ht
  rw [gcd_pairBase hp hq hr ht] at hd
  exact hd

end A211384Track20
#print axioms A211384Track20.reducedSide_eq
#print axioms A211384Track20.reducedSide_dvd
