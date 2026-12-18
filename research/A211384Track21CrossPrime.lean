import A211384Track21CrossEven

/-!
# Quantizing the last two doubling rows at a crossing at twice a prime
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

theorem CrossLast.prime_price (hc : CrossLast 2 q z 1 (2*r)) (hr : r.Prime) :
    mult 2 r < 3*mult 2 z := by
  have h₀ := hc.cost.trans (Nat.mul_le_mul_left _ (greedy _ hc.size))
  have h₁ := Nat.le_of_dvd (Nat.mul_pos (pos _ Nat.prime_two.pos) (pos _ hr.pos))
      ((semi_upper Nat.prime_two hr).trans (Nat.lcm_dvd_mul ..))
  rw [show a 2=3 by decide] at h₁
  have h₂ := Nat.mul_le_mul_left (mult 2 z) h₁
  rw [mul_left_comm,←mul_assoc] at h₂
  rw [mult_eq 2 r] at h₀
  exact Nat.lt_of_mul_lt_mul_right (by omega : mult 2 r*a r<3*mult 2 z*a r)

theorem CrossLast.prime_pay (hc : CrossLast 2 q z 1 (2*r)) (hr : r.Prime)
    (hl : 4*z<r) :
    mult 2 (2*(r-1))*mult 2 (r-1) ≤ mult 2 (2*r)*mult 2 r := by
  have hz := hc.source.hz
  have h₀ := Nat.mul_le_mul_right (a (2*z)) (hc.bound (2*z) (by omega) (by omega))
  rw [←mult_eq,mult_eq 2 z,←mul_assoc] at h₀
  have h₁ := (Nat.mul_le_mul_left _ (show 3≤a z by
    exact (show 3=a 2 by decide).le.trans (increasing.monotone hz))).trans
    (h₀.trans (increasing.monotone (show 2*(2*z)≤r-1 by omega)))
  have h₂ := Nat.mul_le_mul hc.low.le (hc.prime_price hr).le
  rw [mul_left_comm,mul_comm 3] at h₂
  have h₃ := increasing (show 2*(2*(r-1))<2*(2*r) by omega)
  rw [mult_eq 2 (2*(r-1)),mult_eq 2 (r-1),mult_eq 2 (2*r),mult_eq 2 r,
    OMA.A211384.prime_increment _ (by omega : 3≤r) hr,←mul_assoc,←mul_assoc,
    mul_add,mul_one] at h₃
  by_contra! ht
  have h₄ := Nat.mul_le_mul_right (a (r-1)) ht
  rw [Nat.succ_mul] at h₄
  omega

theorem CrossLast.prime_bounds (hc : CrossLast 2 q z 1 (2*r)) (hr : r.Prime)
    (hl : 4*z<r) :
    mult 2 z+2≤ mult 2 r ∧ 3∣mult 2 r ∧
    mult 2 z*mult 2 (r-1) ≤ mult 2 (2*r)*mult 2 r := by
  have hz := hc.source.hz
  have h₀ := (Nat.mul_le_mul_right _ (hc.bound (2*(r-1)) (by omega) (by omega))).trans
    (hc.prime_pay hr hl)
  have h₁ := hc.bound (r-1) (by omega) (by omega)
  have h₂ := (show 3 ∣ a 2 by decide).trans (term_dvd (dvd_mul_right 2 r))
  rw [mult_eq 2 r] at h₂
  refine ⟨?_,(Nat.prime_three.dvd_mul.mp h₂).resolve_right (three_not_prime_term hr (by omega)),h₀⟩
  have hu := hc.low
  by_contra! ht
  have h₃ := (Nat.mul_le_mul_left _ h₁).trans (h₀.trans
    (Nat.mul_le_mul_right _ (Nat.le_sub_one_of_lt hu)))
  have h₄ := h₃.trans (Nat.mul_le_mul_left _ (show mult 2 r≤ mult 2 z+1 by omega))
  rw [Nat.sub_mul,mul_add,one_mul,mul_one] at h₄
  have h₅ := Nat.mul_le_mul_left (mult 2 z) (by omega : 1≤ mult 2 z)
  rw [mul_one] at h₅
  omega

end A211384Track20
#print axioms A211384Track20.CrossLast.prime_price
#print axioms A211384Track20.CrossLast.prime_pay
#print axioms A211384Track20.CrossLast.prime_bounds
