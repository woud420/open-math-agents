import A211384Track21RatioSkip

/-!
# Using the actual quotient loss at an interior block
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


theorem First.crossed (h : First p q z) (hz : 3≤z)
    (hw : mult q z≤ mult q (z-1))
    (hd : d∣M (p*z)) (he : d∣a (p*(z-1))) (hi : beforeLast p z<d) :
    lost p q z<pitch p z ∧ ¬pitch p z∣mult p (q*z) ∧
    ¬(pitch p z).gcd (factorG p q z)∣upperG p q z := by
  have h₀ : lost p q z<pitch p z := by
    by_contra! hh
    have h₁ := Nat.mul_le_mul_right (a z) hh
    rw [pitch_eq h.hp.one_lt hz] at h₁
    have h₂ := (block_skip hz h.hp.one_lt hd he hi).trans (Nat.add_le_add_left h₁ _)
    exact hw.not_gt (h.other_small (by omega : 0<z-1) (by omega) (by unfold block;omega))
  have h₁ : ¬pitch p z∣mult p (q*z) := fun hv =>
    h₀.not_ge (Nat.le_of_dvd (Nat.sub_pos_of_lt h.hd) (Nat.dvd_sub
      (pitch_dvd h.hp.one_lt hz) hv))
  refine ⟨h₀,h₁,fun hh => h₁ ?_⟩
  apply Nat.dvd_of_mul_dvd_mul_left (pair_gcd_pos h.hp.pos h.hq.pos (by omega : 0<z))
  have h₂ := Nat.lcm_dvd (pitch_dvd h.hp.one_lt hz)
    (show factorG p q z ∣ mult p z from Nat.gcd_dvd_left ..)
  have h₃ := Nat.mul_dvd_mul hh h₂
  have ht := h.swap.transfer_upper
  rw [upperG,Nat.gcd_comm,←upperG,factorG,Nat.gcd_comm,←factorG] at ht
  rwa [Nat.gcd_mul_lcm,ht,mul_comm (pitch ..)] at h₃

theorem First.crossed_descent (h : First p q z) (hz : 26≤z) (hc : ¬z.Prime)
    (hd : d∣M (p*z)) (he : d∣a (p*(z-1))) (hi : beforeLast p z<d)
    (hs : pitch p z≤lost p q z ∨ pitch p z∣mult p (q*z) ∨
      (pitch p z).gcd (factorG p q z)∣upperG p q z)
    (hq : narrow q z) :
    Bad z ∧ Earlier (p*q*z) := by
  rw [mul_comm p q]
  apply h.swap.from_one_interior hz hc _ hq
  by_contra! hw
  have hh := h.crossed (by omega) hw hd he hi
  exact hs.elim hh.1.not_ge (fun hv => hv.elim hh.2.1 hh.2.2)

theorem First.binary_crossed (h : First 2 q z) (hz : 26≤z) (hc : ¬z.Prime)
    (hi : (2*z-1).Prime) (hq : narrow q z)
    (hs : pitch 2 z≤lost 2 q z ∨ pitch 2 z∣mult 2 (q*z) ∨
      (pitch 2 z).gcd (factorG 2 q z)∣upperG 2 q z) :
    Bad z ∧ Earlier (2*q*z) := by
  apply h.crossed_descent hz hc (d:=a 2) _ (term_dvd (dvd_mul_right 2 _)) _ hs hq
  · exact Finset.dvd_lcm (f:=a) (Nat.mem_properDivisors.mpr
      ⟨dvd_mul_right ..,by omega⟩)
  unfold beforeLast
  rw [OMA.A211384.prime_increment _ (by omega) hi,show 2*z-1-1=2*(z-1) by omega]
  have : a 2=3 := by decide
  omega

end A211384Track20
#print axioms A211384Track20.First.crossed
#print axioms A211384Track20.First.crossed_descent
#print axioms A211384Track20.First.binary_crossed
