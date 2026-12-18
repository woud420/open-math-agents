import A211384Track21RatioFits
import A211384Track20LargerAll

/-!
# A composite witness below either a prime or composite base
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


/-- A lower bound for a(z) if the step at the chosen composite i is not a unit. -/
def fromStep (i d z : ℕ) := a (i-1)+clearance i d+(z-i)

theorem step_distance (hi : 26≤ i) (hc : ¬i.Prime) (hn : ¬Bad i)
    (hd : d∣a i) (hl : i≤z) : fromStep i d z≤a z := by
  unfold fromStep
  induction z,hl using Nat.le_induction with
  | base => simpa using clearance_min hi hc hn hd
  | succ z hz ih =>
    have := increasing (show z<z+1 by omega)
    omega

def stepSide (p z k b : ℕ) :=
  floorTo ((a (p*z-1)/(pitch p z*b)+1)*pitch p z) (Nat.lcm k (pitch p z))

theorem stepSide_bound (hp : 1<p) (hz : 26≤z) (hb : 0<B) (hl : B≤a z)
    (hd : k∣mult p z) : mult p z≤ stepSide p z k B := by
  apply le_floorTo (Nat.lcm_dvd hd (pitch_dvd hp (by omega)))
  have hu := Nat.le_mul_of_pos_left z (show 0<p by omega)
  have hh := greedy (p*z) (by omega)
  obtain ⟨r,he⟩ := pitch_dvd hp (by omega : 3≤z)
  rw [mul_comm (pitch ..)] at he
  have h₁ : a (p*z)=r*M (p*z) := by rw [mult_eq,he,mul_assoc,pitch_eq hp (by omega)]
  have h₂ : (r-1)*M (p*z)≤a (p*z-1) := by rw [Nat.sub_mul,one_mul];omega
  have h₃ := Nat.mul_le_mul_left (pitch p z) hl
  rw [pitch_eq hp (by omega)] at h₃
  have hv := modulus_pos (show 3≤p*z by omega)
  rw [←pitch_eq hp (by omega)] at hv
  have hw := (Nat.le_div_iff_mul_le (Nat.mul_pos (Nat.pos_of_mul_pos_right hv) hb)).mpr
    ((Nat.mul_le_mul_left (r-1) h₃).trans h₂)
  rw [he]
  exact Nat.mul_le_mul_right _ (by omega)

def stepFits (p q z k b : ℕ) :=
  k*(rowProd p q (z-1)*a (z-1)+a (p*q)) ≤
    topCap p q z k*(stepSide p z k b*stepSide q z k b*a z)

theorem First.room_of_lower (h : First p q z) (hz : 26≤z) (hb : 0<B) (hl : B≤a z) :
    stepFits p q z (factorG p q z) B := by
  have hp := stepSide_bound h.hp.one_lt hz hb hl
    (show factorG p q z∣mult p z from Nat.gcd_dvd_left ..)
  have hq := stepSide_bound h.hq.one_lt hz hb hl
    (show factorG p q z∣mult q z from Nat.gcd_dvd_right ..)
  exact (h.reserve (by omega)).trans
    (Nat.mul_le_mul h.topCap_bound (Nat.mul_le_mul_right _ (Nat.mul_le_mul hp hq)))

theorem First.step_descent (h : First p q z) (hi : 26≤ i) (hc : ¬i.Prime)
    (hl : i≤z) (hd : d∣a i)
    (hf : ¬stepFits p q z (factorG p q z) (fromStep i d z)) :
    Bad i ∧ Earlier (p*q*z) := by
  have hb : Bad i := by
    by_contra hn
    apply hf
    apply h.room_of_lower (by omega) _ (step_distance hi hc hn hd hl)
    unfold fromStep
    have := pos _ (show 0< i-1 by omega)
    omega
  have h₀ : 1<p*q := h.hp.one_lt.trans_le (Nat.le_mul_of_pos_right p h.hq.pos)
  have hw : z<p*q*z := by simpa using Nat.mul_lt_mul_of_pos_right h₀ (show 0<z by omega)
  exact ⟨hb,i,hl.trans_lt hw,hb⟩

end A211384Track20
#print axioms A211384Track20.step_distance
#print axioms A211384Track20.stepSide_bound
#print axioms A211384Track20.First.room_of_lower
#print axioms A211384Track20.First.step_descent
