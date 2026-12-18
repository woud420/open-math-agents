import A211384Track21UnitTransfer
import A211384Track21GcdUniversal
import A211384Track21GcdOddNext
import A211384Track20Row

/-!
# Use the full loss ratio at a first decrease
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


theorem First.full_ratio (h : First p q z) (ht : 1<t) (hl : t<z)
    (hw : rowProd p q z≤rowProd p q t) :
    factorG p q z * a t < upperG p q z * a z := by
  have hz := h.hz
  have h₀ := (Nat.mul_le_mul_right (a t) hw).trans (h.earlier ht hl)
  have h₁ := h₀.trans_lt (increasing (Nat.mul_lt_mul_of_pos_left hl
    (Nat.mul_pos h.hp.pos h.hq.pos)))
  have h₂ := upperG_eq h.hp.pos h.hq.pos (show 0<z by omega)
  rw [←h₂,pairBase_eq,←mul_assoc] at h₁
  have h₃ : rowProd p q z=factorG p q z*factorL p q z :=
    (Nat.gcd_mul_lcm ..).symm
  rw [h₃,mul_right_comm (factorG ..),mul_right_comm (upperG ..)] at h₁
  exact Nat.lt_of_mul_lt_mul_right h₁

theorem First.force_rise (h : First p q z) (ht : 1<t) (hl : t<z)
    (hr : k*upperG p q z≤factorG p q z) (ha : a z≤k*a t) :
    mult p t< mult p z ∨ mult q t< mult q z := by
  by_contra! hh
  have h₁ := (Nat.mul_le_mul_right _ hr).trans_lt
    (h.full_ratio ht hl (Nat.mul_le_mul hh.1 hh.2))
  rw [mul_comm k,mul_assoc] at h₁
  exact ha.not_gt (Nat.lt_of_mul_lt_mul_left h₁)

theorem First.force_double (h : First p q z) (hz : 3≤z)
    (hr : 2*upperG p q z≤factorG p q z)
    (hs : a z≠M z) :
    mult p (z-1)< mult p z ∨ mult q (z-1)< mult q z := by
  apply h.force_rise (by omega) (by omega) hr
  by_contra! hh
  have h₀ := greedy z hz
  exact hs ((A211384Prong.low_multiplier hz (by omega)).resolve_right (by omega))

theorem First.force_semi (h : First p q z)
    (hr : 128*upperG p q z≤127*factorG p q z)
    (hx : x.Prime) (hy : y.Prime) (he : z=x*y) (hu : 500≤y) :
    mult p (z-1)< mult p z ∨ mult q (z-1)< mult q z := by
  have hz := Nat.mul_le_mul hx.two_le hu
  have hf : z<p*q*z := by
    have h₀ : 1<p*q := h.hp.one_lt.trans_le (Nat.le_mul_of_pos_right p h.hq.pos)
    simpa using Nat.mul_lt_mul_of_pos_right h₀ (show 0<z by omega)
  have hg := A211384GrowthTriple.smooth h.prior hx hy hu (he ▸ hf)
  rw [←he] at hg
  by_contra! hh
  have h₁ := Nat.mul_lt_mul_of_pos_left
    (h.full_ratio (by omega : 1<z-1) (by omega) (Nat.mul_le_mul hh.1 hh.2))
    (by decide : 0<127)
  rw [←mul_assoc,mul_left_comm 127 (upperG ..)] at h₁
  have h₂ := (Nat.mul_le_mul_right _ hr).trans_lt (h₁.trans_le (Nat.mul_le_mul_left _ hg))
  rw [mul_comm 128,mul_assoc] at h₂
  exact (lt_irrefl _ h₂)

theorem First.ratio_descent (h : First p q z)
    (hz : 26≤z) (hc : ¬z.Prime)
    (hr : 2*upperG p q z≤factorG p q z)
    (hp : narrow p z) (hq : narrow q z) :
    (Bad z ∧ Earlier (p*q*z)) ∨
      (a z=M z ∧ 2*a (z-1)<a z ∧ ∀ r k : ℕ, r.Prime → z≠r^k) := by
  by_cases ha : a z≤2*a (z-1)
  · left
    rcases h.force_rise (by omega) (by omega) hr ha with hi|hi
    · exact h.from_one_interior hz hc hi hp
    rw [mul_comm p q]
    exact h.swap.from_one_interior hz hc hi hq
  right
  have h₀ := greedy z (by omega)
  exact ⟨(A211384Prong.low_multiplier (by omega : 3≤z) (by omega)).resolve_right
    (by omega),by omega,A211384Prong.no_power (by omega) (by omega)⟩

end A211384Track20
#print axioms A211384Track20.First.full_ratio
#print axioms A211384Track20.First.force_rise
#print axioms A211384Track20.First.force_double
#print axioms A211384Track20.First.force_semi
#print axioms A211384Track20.First.ratio_descent
