import A211384Track21ThreeRepeat
import A211384Track21CrossDyadic
import A211384Track21GcdLocal
import A211384Track20FirstWindow

/-!
# An obstruction at the preceding index, independent of the prime gap
-/
namespace A211384Track20
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy
open A211384Global A211384Edge A211384Prong A211384GreedyTable.Fifth
open A211384GrowthTriple A211384Short A211384EvenTriple A211384Jump17 Finset
open A211384Dual18 A211384Edge18
set_option maxHeartbeats 25000000
set_option maxRecDepth 48000
variable {N n p q r d u v z m x y t k C H i B : ℕ}

open A211384Bit19


theorem First.transfer_loss (h : First p q z) (hz : 3≤z) (ht : 1<t)
    (he : m*t=q*z-1) (ho : ¬2∣p ∨ ¬2∣m)
    (hw : mult p z ≤ mult p t) :
    lost q p z<pitch q z ∧ mult q z<pitch q z*factorG p q z ∧
    ¬pitch q z ∣ mult q (p*z) := by
  have hp := h.hp.pos
  have hn := Nat.le_mul_of_pos_left z h.hq.pos
  have hl := Nat.pos_of_mul_pos_right (by omega : 0< m*t)
  have h₀ : lost q p z<pitch q z := by
    by_contra! hh
    apply hw.not_gt
    apply h.swap.window (by omega : q*z-1<q*z) hl ht he.symm ho
    have h₁ := Nat.mul_le_mul_right (a z) hh
    rw [pitch_eq h.hq.one_lt hz] at h₁
    have := (greedy (q*z) (by omega)).trans h₁
    omega
  have hg := pair_gcd_pos hp h.hq.pos (by omega : 0<z)
  have h₁ := h.swap.loss_times_gcd
  rw [factorG,Nat.gcd_comm,←factorG,←lost] at h₁
  refine ⟨h₀,h₁.trans_lt (Nat.mul_lt_mul_of_pos_right h₀ hg),fun hv => ?_⟩
  exact h₀.not_ge (Nat.le_of_dvd (Nat.sub_pos_of_lt h.swap.hd)
    (Nat.dvd_sub (pitch_dvd h.hq.one_lt hz) hv))

theorem First.transfer_upper (h : First p q z) :
    upperG p q z * mult q z = factorG p q z * mult q (p*z) := by
  have hz : 0<z := by have := h.hz;omega
  apply Nat.eq_of_mul_eq_mul_right (pos _ (Nat.mul_pos h.hp.pos hz))
  have he := pair_budget q p z
  rw [pairBase,Nat.lcm_comm,←pairBase,factorG,Nat.gcd_comm,←factorG] at he
  rw [mul_assoc,mul_assoc,he,←mult_eq,mul_left_comm q p,←mul_assoc,
    upperG_eq h.hp.pos h.hq.pos hz,mul_assoc,mul_comm]

theorem First.transfer_gcd (h : First p q z) (hz : 3≤z) (ht : 1<t)
    (he : m*t=q*z-1) (ho : ¬2∣p ∨ ¬2∣m)
    (hw : mult p z ≤ mult p t) :
    ¬ (pitch q z).gcd (factorG p q z) ∣ upperG p q z := by
  intro hh
  apply (h.transfer_loss hz ht he ho hw).2.2
  apply Nat.dvd_of_mul_dvd_mul_left (pair_gcd_pos h.hp.pos h.hq.pos (by omega : 0<z))
  have h₁ := Nat.lcm_dvd (pitch_dvd h.hq.one_lt hz)
    (show factorG p q z ∣ mult q z from Nat.gcd_dvd_right ..)
  have h₂ := Nat.mul_dvd_mul hh h₁
  rwa [Nat.gcd_mul_lcm,h.transfer_upper,mul_comm (pitch ..)] at h₂

theorem First.transfer_prime (h : First p q z) (hz : z.Prime) (hz' : 3≤z)
    (ht : 1<t) (he : m*t=q*z-1) (ho : ¬2∣p ∨ ¬2∣m)
    (hw : mult p z ≤ mult p t) :
    ¬ (a q).gcd (mult p z) ∣ upperG p q z := by
  intro hh
  apply h.transfer_gcd hz' ht he ho hw
  apply dvd_trans _ hh
  have h₁ : pitch q z ∣ a q := by
    apply Nat.dvd_of_mul_dvd_mul_right (pos _ hz.pos)
    rw [pitch_eq h.hq.one_lt hz']
    exact (semi_upper h.hq hz).trans (Nat.lcm_dvd_mul ..)
  exact Nat.dvd_gcd ((Nat.gcd_dvd_left ..).trans h₁)
    ((Nat.gcd_dvd_right ..).trans (Nat.gcd_dvd_left ..))

end A211384Track20
#print axioms A211384Track20.First.transfer_loss
#print axioms A211384Track20.First.transfer_upper
#print axioms A211384Track20.First.transfer_gcd
#print axioms A211384Track20.First.transfer_prime
