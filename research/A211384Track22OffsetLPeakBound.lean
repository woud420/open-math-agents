import A211384Track22OffsetLBertrand

/-!
# An absolute polynomial bound for the smaller prime at a first strict decrease
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}

theorem offset_expand (v z : Nat) :
    4*v^600000*(576*(5*v^300000*z)^5)=7200000*z^5*v^2100000 := by
  rw [Nat.mul_pow,Nat.mul_pow,←Nat.pow_mul]
  rw [show 2100000=600000+300000*5 by decide,Nat.pow_add]
  rw [show 7200000=4*(576*5^5) by decide]
  ring

theorem Peak.offset_split (h : Peak p q z) (hz : 24≤z)
    (hm : 6*z≤v) (hb : 10000000000≤v) :
    p < 4*v^600000 ∨ q < 7200000*z^5*v^2100000 := by
  rw [←offset_expand]
  exact h.offset_barrier hz hm hb

set_option exponentiation.threshold 2100006 in
theorem Peak.offset_small_prime (h : Peak p q z) (hz : 24≤z)
    (hm : 6*z≤v) (hb : 10000000000≤v) (hl : p≤q) :
    p < v^2100006 := by
  rcases h.offset_barrier hz hm hb with h₁|h₂
  · have hu : 4*v^600000≤v^600001 := by
      rw [show v^600001=v*v^600000 from @Nat.pow_succ' v 600000]
      exact Nat.mul_le_mul_right _ (by omega)
    exact Nat.lt_of_lt_of_le h₁ (Nat.le_trans hu
      (Nat.pow_le_pow_right (by omega) (by decide)))
  rw [offset_expand] at h₂
  apply Nat.lt_of_lt_of_le (Nat.lt_of_le_of_lt hl h₂)
  rw [show v^2100006=v^6*v^2100000 from Nat.pow_add v 6 2100000,
    show v^6=v*v^5 from @Nat.pow_succ' v 5]
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul (by omega)
    (Nat.pow_le_pow_left (by omega) _))

theorem Peak.offset_absolute (h : Peak p q z) (hz : 24≤z) (hl : p≤q) :
    p < max (6*z) 10000000000 ^ 2100006 :=
  h.offset_small_prime hz (Nat.le_max_left ..) (Nat.le_max_right ..) hl

end A211384Rounding
#print axioms A211384Rounding.offset_expand
#print axioms A211384Rounding.Peak.offset_split
#print axioms A211384Rounding.Peak.offset_small_prime
#print axioms A211384Rounding.Peak.offset_absolute
