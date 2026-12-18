import A211384Track21ThreeBefore
import A211384GrowthTripleSmooth

/-!
# The common factor and the greedy modulus just after an earlier multiple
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


theorem First.three_cost (h : First p q z) (ht : k*z<t)
    (hq : t≤q*z) (hk : 0<k) (ho : ¬2∣p ∨ ¬2∣k)
    (ha : mult p t≤ mult p (q*z)) :
    a t<factorG p q z*(a t-a (k*z)) := by
  have hp := h.hp.pos
  have hz := h.hz
  have hg : 0<factorG p q z := Nat.gcd_pos_of_pos_left _ (hp.trans_le
    (mult_lower (by omega) _))
  have h₀ := mono_product h.prior hp h.hz hk ho
    (by rw [mul_assoc,mul_assoc];exact Nat.mul_lt_mul_of_pos_left (ht.trans_le hq) hp)
  have h₁ := Nat.mul_le_mul_right (a (k*z)) h₀
  have h₂ := Nat.mul_le_mul_right (a t) ha
  have h₃ := increasing (Nat.mul_lt_mul_of_pos_left ht hp)
  rw [←mult_eq] at h₁ h₂
  have h₄ := Nat.mul_lt_mul_of_pos_left (h₁.trans_lt (h₃.trans_le h₂)) hg
  have h₅ := Nat.mul_le_mul_right (a t) h.quotient_loss
  rw [←mul_assoc,←mul_assoc] at h₄
  have h₆ := h₄.trans_le h₅
  rw [mul_comm (factorG ..),mul_comm (factorG ..-1),mul_assoc,mul_assoc] at h₆
  have h₇ := Nat.lt_of_mul_lt_mul_left h₆
  rw [Nat.sub_mul,one_mul] at h₇
  rw [Nat.mul_sub]
  omega

theorem First.three_semi_cost (h : First p q z)
    (hu : u.Prime) (hv : v.Prime) (ht : k*z+1=u*v)
    (hq : u*v≤q*z) (hk : 0<k) (ho : ¬2∣p ∨ ¬2∣k)
    (ha : mult p (u*v)≤ mult p (q*z)) :
    mult 2 v<4*factorG p q z ∧ (120000≤v → 2^120<factorG p q z) := by
  have hl : u*v<p*q*z := by
    rw [mul_assoc]
    have hh := Nat.mul_pos h.hq.pos (show 0<z by have := h.hz;omega)
    exact hq.trans_lt (by simpa using Nat.mul_lt_mul_of_pos_right h.hp.one_lt hh)
  have h₁ := h.three_cost (by omega : k*z<u*v) hq hk ho ha
  rw [show k*z=u*v-1 by omega] at h₁
  have h₂ := A211384GrowthTriple.semiprime_jump h.prior hu hv hl
  have h₃ := Nat.mul_lt_mul_of_pos_left h₁
    (Nat.zero_lt_two.trans_le (mult_lower hv.pos 2))
  rw [mul_left_comm] at h₃
  have h₄ := h₃.trans_le (Nat.mul_le_mul_left _ h₂)
  rw [←mul_assoc (factorG ..),mul_comm _ 4] at h₄
  have h₅ := Nat.lt_of_mul_lt_mul_right h₄
  refine ⟨h₅,fun hh => ?_⟩
  have := high_binary h.prior hh ((Nat.mul_le_mul_right _ hu.two_le).trans_lt hl)
  omega

theorem First.three_one (h : First p q z) (hz : z.Prime)
    (hs : p≤944) (hl : 2*p<q) (hk : 0<k)
    (he : m*(k*z+1)=q*z-1) (ho : ¬2∣p ∨ ¬2∣m) (ho' : ¬2∣p ∨ ¬2∣k) :
    CrossLast p q z k (k*z+1) ∧
    a (k*z+1)<factorG p q z*(a (k*z+1)-a (k*z)) ∧
    (p≤k → ¬(k*z+1).Prime) ∧
    (∀ u v : ℕ, u.Prime → v.Prime → k*z+1=u*v →
       mult 2 v<4*factorG p q z ∧ (120000≤v → 2^120<factorG p q z)) := by
  obtain ⟨d,hc,h₀⟩ := h.three_interval hz hs hl hk (Nat.lt_succ_self _) he ho ho'
  have hi := hc.index
  rw [show d=k*z+1 by omega] at hc
  have h₁ := h.three_divisor hz hs hl (by have := hc.size;omega) he ho
  refine ⟨hc,h.three_cost (Nat.lt_succ_self _) hc.right hk ho' h₁,
    fun hk' => (hc.large_jump ((Nat.mul_le_mul_right _ hk').trans (Nat.le_succ _))).2.2,?_⟩
  intro u v hu hv hh
  exact h.three_semi_cost hu hv hh (hh ▸ hc.right) hk ho' (hh ▸ h₁)

end A211384Track20
#print axioms A211384Track20.First.three_cost
#print axioms A211384Track20.First.three_semi_cost
#print axioms A211384Track20.First.three_one
