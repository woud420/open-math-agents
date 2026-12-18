import A211384Track21RatioCeiling
import A211384Track21GcdExact

/-!
# Rounding the sides and the top at the same lower gcd
-/
namespace A211384Track20
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy
open A211384Global A211384Edge A211384Prong A211384GreedyTable.Fifth
open A211384GrowthTriple A211384Short A211384EvenTriple A211384Jump17 Finset
open A211384Dual18 A211384Edge18
set_option maxHeartbeats 22500000
set_option maxRecDepth 48000
variable {N n p q r d u v z m x y t k C H i B : ℕ}

open A211384Bit19
open A211384Reflect19
variable {l V s : ℕ}


/-- Round down to a multiple of the modulus. -/
def floorTo (u m : ℕ) := u/m*m

theorem floorTo_le : floorTo u m≤u := Nat.div_mul_le_self ..

theorem le_floorTo (hd : m∣t) (hl : t≤u) : t≤floorTo u m := by
  have hh := Nat.mul_le_mul_right m (show t/m≤u/m from Nat.div_le_div_right hl)
  rwa [Nat.div_mul_cancel hd] at hh

def sideCap (p z d k : ℕ) :=
  floorTo (ceilingAt p z d) (Nat.lcm k (pitch p z))

def topCap (p q z k : ℕ) := floorTo (k-1) (pairCarry p q z)

theorem sideCap_bound (hp : 1<p) (hz : 26≤z) (hc : ¬z.Prime) (hn : ¬Bad z)
    (hd : d∣a z) (hg : k∣mult p z) : mult p z≤ sideCap p z d k :=
  le_floorTo (Nat.lcm_dvd hg (pitch_dvd hp (by omega))) (ceilingAt_bound hp hz hc hn hd)

theorem First.topCap_bound (h : First p q z) :
    upperG p q z≤topCap p q z (factorG p q z) := by
  have hh := h.strict_upperG
  apply le_floorTo _ (by omega)
  have := h.hz
  rw [upperG_decomposition h.hp h.hq (by omega)]
  exact dvd_mul_right ..

/-- A necessary inequality using a candidate gcd k, with no upper quotients. -/
def fits (p q z d k : ℕ) :=
  k*(rowProd p q (z-1)*a (z-1)+a (p*q)) ≤
    topCap p q z k*(sideCap p z d k*sideCap q z d k*(a (z-1)+M z))

theorem First.fits_of_not_bad (h : First p q z) (hz : 26≤z) (hc : ¬z.Prime)
    (hn : ¬Bad z) (hd : d∣a z) : fits p q z d (factorG p q z) := by
  have hp := sideCap_bound h.hp.one_lt hz hc hn hd
    (show factorG p q z∣mult p z from Nat.gcd_dvd_left ..)
  have hq := sideCap_bound h.hq.one_lt hz hc hn hd
    (show factorG p q z∣mult q z from Nat.gcd_dvd_right ..)
  have ha : a z≤a (z-1)+M z := by have := greedy z (by omega);omega
  exact (h.reserve (by omega)).trans
    (Nat.mul_le_mul h.topCap_bound (Nat.mul_le_mul (Nat.mul_le_mul hp hq) ha))

theorem First.fits_descent (h : First p q z) (hz : 26≤z) (hc : ¬z.Prime)
    (hd : d∣a z) (hf : ¬fits p q z d (factorG p q z)) :
    Bad z ∧ Earlier (p*q*z) := by
  have hb : Bad z := by by_contra hn;exact hf (h.fits_of_not_bad hz hc hn hd)
  have h₀ : 1<p*q := h.hp.one_lt.trans_le (Nat.le_mul_of_pos_right p h.hq.pos)
  exact ⟨hb,z,by simpa using Nat.mul_lt_mul_of_pos_right h₀ (show 0<z by omega),hb⟩

end A211384Track20
#print axioms A211384Track20.floorTo_le
#print axioms A211384Track20.le_floorTo
#print axioms A211384Track20.sideCap_bound
#print axioms A211384Track20.First.topCap_bound
#print axioms A211384Track20.First.fits_of_not_bad
#print axioms A211384Track20.First.fits_descent
