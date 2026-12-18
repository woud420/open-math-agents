import A211384Track21PrimePrior
import A211384Track21Narrow
import A211384Track21TripleTransfer

/-!
# A descent test using only one interior block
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


/-- Moving through a unit step costs a full factor G if the lower
    quotient has not yet risen. -/
theorem First.unit_transfer (h : First p q z)
    (ht : 1<t) (hm : 0< m) (he : m*t+1=x) (hx : x≤q*z)
    (ho : ¬2∣p ∨ ¬2∣m) (hu : a x=a (m*t)+1)
    (hlow : mult p x≤ mult p (q*z)) (hh : mult p z≤ mult p t) :
    a x<factorG p q z := by
  have h₁ := mono_product h.prior h.hp.pos ht hm ho
    (by rw [mul_assoc,mul_assoc];exact Nat.mul_lt_mul_of_pos_left (by omega) h.hp.pos)
  have h₂ := Nat.mul_le_mul_right (a (m*t)) (hh.trans h₁)
  have h₃ := Nat.mul_le_mul_right (a x) hlow
  rw [←mult_eq] at h₂ h₃
  have h₄ := increasing (Nat.mul_lt_mul_of_pos_left (show m*t<x by omega) h.hp.pos)
  have hg := pair_gcd_pos h.hp.pos h.hq.pos (by have := h.hz;omega : 0<z)
  have h₅ := Nat.mul_lt_mul_of_pos_left (h₂.trans_lt (h₄.trans_le h₃)) hg
  rw [←mul_assoc,←mul_assoc] at h₅
  have h₆ := h₅.trans_le (Nat.mul_le_mul_right _ h.quotient_loss)
  rw [mul_comm (factorG ..),mul_comm (factorG ..-1),mul_assoc,mul_assoc] at h₆
  have h₇ := Nat.lt_of_mul_lt_mul_left h₆
  rw [Nat.sub_mul,one_mul,hu,mul_add,mul_one] at h₇
  omega

theorem TopBase.transfer_prime_unit (h : TopBase p q z)
    (hq : z<q) (ho : ¬2∣p ∨ ¬2∣z)
    (ht : 1<t) (he : m*t=q-1) (hm : ¬2∣p ∨ ¬2∣m)
    (hs : factorG p q z≤a q) :
    mult p t< mult p z := by
  have hz := h.hz
  have h₁ := h.after hq (mul_comm ..) ho
  by_contra! hh
  exact hs.not_gt (h.toFirst.unit_transfer ht
    (Nat.pos_of_mul_pos_right (by omega : 0< m*t)) (by omega : m*t+1=q)
    (Nat.le_mul_of_pos_right _ (by omega)) hm
    (by rw [he];exact OMA.A211384.prime_increment q (by omega) h.hq) h₁ hh)

theorem First.from_one_interior (h : First p q z) (hz : 26≤z) (hc : ¬z.Prime)
    (hi : mult p (z-1)< mult p z) (hn : narrow p z) :
    Bad z ∧ Earlier (p*q*z) := by
  have hb := narrow_descent h.hp.one_lt hz hc hi hn
  have h₀ : 1<p*q := h.hp.one_lt.trans_le (Nat.le_mul_of_pos_right p h.hq.pos)
  exact ⟨hb,z,by simpa using Nat.mul_lt_mul_of_pos_right h₀ (show 0<z by omega),hb⟩

theorem TopBase.one_interior (h : TopBase p q z)
    (hz : 26≤z) (hc : ¬z.Prime) (hn : narrow p z)
    (hq : z<q) (ho : ¬2∣p ∨ ¬2∣z)
    (he : m*(z-1)=q-1) (hm : ¬2∣p ∨ ¬2∣m)
    (hs : factorG p q z≤a q ∨ p*z≤q) :
    Bad z ∧ Earlier (p*q*z) := by
  apply h.toFirst.from_one_interior hz hc _ hn
  rcases hs with hs|hs
  · exact h.transfer_prime_unit hq ho (by omega) he hm hs
  exact (h.prime_divisor hs ho (by omega) he hm).trans_lt h.hd

theorem First.one_interior (h : First p q z)
    (hz : 26≤z) (hc : ¬z.Prime) (hn : narrow p z)
    (he : m*(z-1)=q*z-1) (hm : ¬2∣p ∨ ¬2∣m)
    (hs : (pitch q z).gcd (factorG p q z) ∣ upperG p q z ∨
      pitch q z≤lost q p z ∨ pitch q z*factorG p q z≤ mult q z) :
    Bad z ∧ Earlier (p*q*z) := by
  apply h.from_one_interior hz hc _ hn
  by_contra! hh
  rcases hs with hs|hs|hs
  · exact h.transfer_gcd (by omega) (by omega) he hm hh hs
  · exact (h.transfer_loss (by omega) (by omega) he hm hh).1.not_ge hs
  exact (h.transfer_loss (by omega) (by omega) he hm hh).2.1.not_ge hs

end A211384Track20
#print axioms A211384Track20.First.unit_transfer
#print axioms A211384Track20.TopBase.transfer_prime_unit
#print axioms A211384Track20.First.from_one_interior
#print axioms A211384Track20.TopBase.one_interior
#print axioms A211384Track20.First.one_interior
