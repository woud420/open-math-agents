import A211384Edge18Reverse

/-!
# Lower the target of the relative growth bound to sixteen thousand
-/
namespace A211384Edge18
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy
open A211384Global A211384Edge A211384Prong A211384GreedyTable.Fifth
open A211384GrowthTriple A211384Short A211384EvenTriple A211384Jump17 Finset
set_option maxHeartbeats 3000000
set_option maxRecDepth 48000
variable {N n p q r d u v z m x y t k C H i B : ℕ}

open A211384Dual18

theorem base_lower : 2^63≤a 16000 := by
  have hs (i : ℕ) (hi : 500≤ i) (hu : i≤8000) : 256*a i ≤ a (2*i) := by
    rw [mult_eq]
    exact Nat.mul_le_mul_right _ (seed_two hi (by omega))
  have h₀ := prime_floor
  have h₁ := hs 500 (by decide) (by decide)
  have h₂ := hs 1000 (by decide) (by decide)
  have h₃ := hs 2000 (by decide) (by decide)
  have h₄ := hs 4000 (by decide) (by decide)
  have h₅ := hs 8000 (by decide) (by decide)
  change 256*a 500≤a 1000 at h₁
  change 256*a 1000≤a 2000 at h₂
  change 256*a 2000≤a 4000 at h₃
  change 256*a 4000≤a 8000 at h₄
  change 256*a 8000≤a 16000 at h₅
  omega

private theorem initial_numbers (hy : 0<y) (ha : y≤32 → u≤360)
    (hb : u≤2^40) (hc : 2^63≤v) : 16000^12*u^5 ≤ y^12*v^5 := by
  by_cases h : y≤32
  · exact Nat.le_trans (Nat.mul_le_mul_left (16000^12) (Nat.pow_le_pow_left (ha h) 5))
      (Nat.le_trans (by decide : 16000^12*360^5 ≤ 1^12*(2^63)^5)
        (Nat.mul_le_mul (Nat.pow_le_pow_left hy 12) (Nat.pow_le_pow_left hc 5)))
  exact Nat.le_trans (Nat.mul_le_mul_left (16000^12) (Nat.pow_le_pow_left hb 5))
    (Nat.le_trans (by decide : 16000^12*(2^40)^5 ≤ 32^12*(2^63)^5)
      (Nat.mul_le_mul (Nat.pow_le_pow_left (by omega : 32≤y) 12) (Nat.pow_le_pow_left hc 5)))

theorem initial_range (hy : 0<y) (hu : y≤600) :
    16000^12*a y^5 ≤ y^12*a 16000^5 := by
  refine initial_numbers hy ?_ ((increasing.monotone (by omega : y≤1000)).trans thousand) base_lower
  intro h
  have hb := increasing.monotone h
  rw [show a 32=360 by rw [←table_eq 32 (by decide) (by decide)];decide +kernel] at hb
  exact hb

theorem interval_power (hy : 0<y) (ho : y≤x) (hu : x≤2*d)
    (hs : 600≤y ∨ 16000≤x) (he : ¬Earlier (2*d)) :
    x^12*a y^5 ≤ (2*y)^12*a x^5 := by
  by_cases h : 600≤y
  · exact before_power h ho hu he
  have hb := initial_range hy (by omega)
  have hc := before_power (by decide : 600≤16000) (by omega : 16000≤x) hu he
  apply Nat.le_of_mul_le_mul_left _ (by decide : 0<16000^12)
  calc
    _ = x^12*(16000^12*a y^5) := by rw [mul_left_comm]
    _ ≤ x^12*(y^12*a 16000^5) := Nat.mul_le_mul_left _ hb
    _ = y^12*(x^12*a 16000^5) := by rw [mul_left_comm]
    _ ≤ y^12*((2*16000)^12*a x^5) := Nat.mul_le_mul_left _ hc
    _ = _ := by rw [mul_pow,mul_pow 2 y];ring

end A211384Edge18
#print axioms A211384Edge18.base_lower
#print axioms A211384Edge18.initial_range
#print axioms A211384Edge18.interval_power
