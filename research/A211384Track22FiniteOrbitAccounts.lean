import A211384Track22FiniteOrbitJoin

/-!
# A strict lower bound on the price of a binary jump
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

set_option exponentiation.threshold 10000000
theorem orbit_accounts (hk : 0<k) (hy : 0<y) (hl : k*y<d) (ht : b≤d)
    (hu : (d^513)^8193≤(k^512)^8193*(k^8192*b^31)^303) :
    y^4193616<k^2483376 := by
  have h₁ := Nat.pow_le_pow_left ht 31
  have h₂ := le_trans hu (Nat.mul_le_mul_left _
    (Nat.pow_le_pow_left (Nat.mul_le_mul_left (k^8192) h₁) 303))
  rw [Nat.mul_pow,←Nat.mul_assoc,←Nat.pow_mul,←Nat.pow_mul,←Nat.pow_mul,
    ←Nat.pow_add,←Nat.pow_mul] at h₂
  change d^(4193616+9393)≤k^(4193616+2483376)*d^9393 at h₂
  rw [Nat.pow_add,Nat.pow_add] at h₂
  have h₃ := Nat.le_of_mul_le_mul_right h₂ (Nat.pow_pos (Nat.lt_trans
    (Nat.mul_pos hk hy) hl))
  have h₄ := Nat.pow_lt_pow_left hl (by decide : (4193616:Nat)≠0)
  rw [Nat.mul_pow] at h₄
  exact Nat.lt_of_mul_lt_mul_left (lt_of_lt_of_le h₄ h₃)

theorem orbit_accounts_simple (hk : 0<k)
    (hl : y^4193616<k^2483376) : y^27<k^16 := by
  apply Nat.lt_of_not_ge
  intro hu
  have h₁ := Nat.pow_le_pow_left hu 4193616
  have h₂ := Nat.pow_lt_pow_left hl (by decide : (27:Nat)≠0)
  rw [←Nat.pow_mul,←Nat.pow_mul,Nat.mul_comm 27] at h₁
  rw [←Nat.pow_mul,←Nat.pow_mul] at h₂
  exact not_lt_of_ge (Nat.pow_le_pow_right hk
    (by decide : 2483376*27≤16*4193616)) (lt_of_le_of_lt h₁ h₂)

end A211384Rounding
#print axioms A211384Rounding.orbit_accounts
#print axioms A211384Rounding.orbit_accounts_simple
