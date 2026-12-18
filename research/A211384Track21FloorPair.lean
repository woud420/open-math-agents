import A211384Track21FloorBound
import A211384Track21ThreeBefore

/-!
# Low divisors of two neighboring indices force a large intervening increment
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


theorem TopBase.low_pair (h : TopBase p q z) (hz : z.Prime) (hp : p≤944)
    (hq : 2*p<q) (ht : z<t) (he : m*t=q*z ∨ m*t=q*z-1) (ho : ¬2∣p ∨ ¬2∣m) :
    mult p t≤ mult p (q*z) := by
  rcases he with hh|hh
  · exact h.after ht hh ho
  exact h.toFirst.three_divisor hz hp hq (h.hz.trans ht) hh ho

theorem TopBase.pair_cross (h : TopBase p q z) (hz : z.Prime) (hp : p≤944)
    (hq : 2*p<q) (ht : z<t) (he : m*t=q*z ∨ m*t=q*z-1) (ho : ¬2∣p ∨ ¬2∣m)
    (hk : 0<k) (ho' : ¬2∣p ∨ ¬2∣k) (hl : k*z<t) :
    (mult p z-mult p (q*z))*a t < mult p z*(a t-a (k*z)) := by
  have ht' : t≤q*z := by
    have hm : 0< m := Nat.pos_of_mul_pos_right (show 0< m*t by
      have := Nat.mul_le_mul h.hq.two_le hz.two_le
      omega)
    have := Nat.le_mul_of_pos_left t hm
    omega
  have hv := mono_product h.prior h.hp.pos h.hz hk ho'
    (by rw [mul_assoc,mul_assoc];exact Nat.mul_lt_mul_of_pos_left (hl.trans_le ht') h.hp.pos)
  have h₁ := Nat.mul_le_mul_right (a (k*z)) hv
  have h₂ := Nat.mul_le_mul_right (a t) (h.low_pair hz hp hq ht he ho)
  have h₃ := increasing (Nat.mul_lt_mul_of_pos_left hl h.hp.pos)
  rw [←mult_eq] at h₁ h₂
  have h₄ := h₁.trans_lt (h₃.trans_le h₂)
  rw [Nat.sub_mul,Nat.mul_sub]
  have := Nat.mul_le_mul_right (a t) h.hd.le
  omega

theorem TopBase.pair_cost (h : TopBase p q z) (hz : z.Prime) (hp : p≤944)
    (hq : 2*p<q) (ht : z<t) (he : m*t=q*z ∨ m*t=q*z-1) (ho : ¬2∣p ∨ ¬2∣m)
    (hk : 0<k) (ho' : ¬2∣p ∨ ¬2∣k) (hl : k*z<t) :
    a t < factorG p q z*(a t-a (k*z)) ∧ a t/M t<factorG p q z ∨ k*z+1<t := by
  rcases lt_or_eq_of_le (Nat.succ_le_of_lt hl) with hh|hh
  · exact .inr hh
  have h₀ := h.pair_cross hz hp hq ht he ho hk ho' hl
  have hg : 0<factorG p q z := Nat.gcd_pos_of_pos_left _ (h.hp.pos.trans_le
    (mult_lower hz.pos _))
  have h₁ := Nat.mul_le_mul_right (a t) h.toFirst.loss_times_gcd
  rw [mul_right_comm _ (factorG ..)] at h₁
  have h₁ := h₁.trans_lt (Nat.mul_lt_mul_of_pos_right h₀ hg)
  rw [mul_assoc (mult p z),mul_comm _ (factorG ..)] at h₁
  have h₂ := Nat.lt_of_mul_lt_mul_left h₁
  have h₃ : 3≤t := by have := h.hz;omega
  left
  refine ⟨h₂,(Nat.div_lt_iff_lt_mul (modulus_pos h₃)).mpr ?_⟩
  apply h₂.trans_le
  rw [show k*z=t-1 by omega]
  exact Nat.mul_le_mul_left _ (greedy _ h₃)

end A211384Track20
#print axioms A211384Track20.TopBase.low_pair
#print axioms A211384Track20.TopBase.pair_cross
#print axioms A211384Track20.TopBase.pair_cost
