import A211384Track21ThreeCost
import A211384Track21FloorBound

/-!
# Losing at least three units when passing to the larger prime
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


theorem TopBase.three_prime (h : TopBase 2 q z) (hz : z.Prime)
    (hq : z<q) :
    mult 2 q≤ mult 2 (q*z) ∧ mult 2 q+3≤ mult 2 z := by
  have hz₀ := h.binary_floor
  have hz₁ := hz.eq_two_or_odd
  have h₀ := h.after hq (mul_comm ..) (.inr (by omega))
  have h₁ : ∀ r : ℕ, r.Prime → 3≤r → 3∣mult 2 r := by
    intro r hr hr'
    have h₂ := (show 3∣a 2 by decide).trans (term_dvd (dvd_mul_right 2 r))
    rw [mult_eq 2 r] at h₂
    exact (Nat.prime_three.dvd_mul.mp h₂).resolve_right (three_not_prime_term hr (by omega))
  have := h₁ z hz (by omega)
  have := h₁ q h.hq (by omega)
  have := h.hd
  omega

theorem TopBase.three_prime_before (h : TopBase 2 q z) (hz : z.Prime)
    (hq : 2*z<q) :
    mult 2 (q-1)≤ mult 2 q ∧ mult 2 q+3≤ mult 2 z := by
  have hz₀ := h.binary_floor
  obtain ⟨h₀,h₁⟩ := h.three_prime hz (by omega)
  refine ⟨?_,h₁⟩
  have h₂ := increasing hq
  rw [mult_eq 2 z, OMA.A211384.prime_increment _ (by omega : 3≤q) h.hq] at h₂
  have h₃ := Nat.le_mul_of_pos_right (mult 2 z) (pos z hz.pos)
  have h₄ := increasing (by omega : 2*(q-1)<2*q)
  rw [mult_eq 2 (q-1),mult_eq 2 q, OMA.A211384.prime_increment _ (by omega : 3≤q) h.hq,
    mul_add,mul_one] at h₄
  by_contra! hh
  have h₅ := Nat.mul_le_mul_right (a (q-1)) hh
  rw [Nat.succ_mul] at h₅
  omega

theorem TopBase.three_prime_half (h : TopBase 2 q z) (hz : z.Prime)
    (hk : 3≤k) (ho : ¬2∣k) (hq : q=k*z+2)
    (hr : r.Prime) (he : 2*r=k*z+1) :
    mult 2 r< mult 2 z ∧ mult 2 r<3*factorG 2 q z ∧
      mult 2 (2*r)+3≤ mult 2 z := by
  have ht := Nat.mul_le_mul_right z hk
  have hn := h.binary_floor
  have hkz := Nat.le_mul_of_pos_right k hz.pos
  obtain ⟨ha,hb⟩ := h.three_prime_before hz (by omega)
  rw [show q-1=2*r by omega] at ha
  have h₀ := mono_product h.prior h.hp.pos h.hz (by omega : 0<k) (.inr ho)
    (Nat.mul_lt_mul_of_pos_right (by omega : 2*k<2*q) hz.pos)
  have h₁ := Nat.mul_le_mul_right (a (k*z)) h₀
  rw [←mult_eq] at h₁
  have h₂ := increasing (by omega : 2*(k*z)<2*(2*r))
  rw [mult_eq 2 (2*r)] at h₂
  have h₃ := Nat.le_of_dvd (Nat.mul_pos (pos _ Nat.prime_two.pos) (pos _ hr.pos))
    ((semi_upper Nat.prime_two hr).trans (Nat.lcm_dvd_mul ..))
  rw [show a 2=3 by decide] at h₃
  have h₄ := greedy (2*r) (by omega)
  rw [show 2*r-1=k*z by omega] at h₄
  have h₅ : a (2*r)≤a (k*z)+3*a r := by omega
  have h₆ := Nat.mul_le_mul_right (a (2*r)) (by omega : mult 2 (2*r)+3≤ mult 2 z)
  rw [add_mul] at h₆
  have h₇ := Nat.mul_le_mul_left (mult 2 z) h₅
  rw [mul_add,mul_left_comm _ 3] at h₇
  have h₈ : a (2*r)< mult 2 z*a r := by omega
  rw [mult_eq 2 r] at h₈
  have hu : 2*r≤q*z := by have := Nat.le_mul_of_pos_right q hz.pos;omega
  have h₉ := h.toFirst.three_cost (by omega : k*z<2*r) hu (by omega) (.inr ho)
    (ha.trans (h.three_prime hz (by omega)).1)
  have h₁₀ := h₉.trans_le (Nat.mul_le_mul_left _ (by omega : a (2*r)-a (k*z)≤3*a r))
  rw [mul_left_comm _ 3,←mul_assoc, mult_eq 2 r] at h₁₀
  exact ⟨Nat.lt_of_mul_lt_mul_right h₈,Nat.lt_of_mul_lt_mul_right h₁₀,by omega⟩

end A211384Track20
#print axioms A211384Track20.TopBase.three_prime
#print axioms A211384Track20.TopBase.three_prime_before
#print axioms A211384Track20.TopBase.three_prime_half
