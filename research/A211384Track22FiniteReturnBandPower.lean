import A211384Track22FiniteReturnBandPrice

/-!
# A uniform power comparison for a subquartic cutoff
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem return_band_power (hz : z≠0) (hq : z^161≤q^41)
    (hm : 41*(2+k)+65*t≤120*Nat.log 2 z) :
    4*2^k*3^t*z≤q := by
  have hp := Nat.pow_le_pow_left (Nat.pow_log_le_self 2 hz) 120
  rw [←Nat.pow_mul,Nat.mul_comm (Nat.log 2 z)] at hp
  have hv : (4*2^k*3^t)^41≤z^120 := by
    rw [Nat.mul_pow,Nat.mul_pow,←Nat.pow_mul,←Nat.pow_mul,Nat.mul_comm t,
      Nat.mul_comm k,Nat.pow_mul 3]
    apply Nat.le_trans (Nat.mul_le_mul_left _
      (Nat.pow_le_pow_left (by decide : 3^41≤2^65) t))
    apply Nat.le_trans _ (Nat.le_trans (Nat.pow_le_pow_right (by decide) hm) hp)
    rw [Nat.mul_add,Nat.pow_add,Nat.pow_add,Nat.pow_mul 2 65]
  by_contra! ht
  have := Nat.pow_lt_pow_left ht (by decide : 41≠0)
  rw [Nat.mul_pow] at this
  have h₁ := Nat.mul_le_mul_right (z^41) hv
  rw [←Nat.pow_add] at h₁
  exact Nat.not_le_of_lt this (Nat.le_trans h₁ hq)

theorem return_band_hq (hz : 1<z) (hq : z^161≤q^41) : z<q := by
  by_contra! ht
  exact Nat.not_le_of_lt (Nat.pow_lt_pow_right hz (by decide : 41<161))
    (Nat.le_trans hq (Nat.pow_le_pow_left ht _))

theorem return_band_dyad (hi : 2^i<s) (hj : j=Nat.log 2 z) (hw : k+t+i=j+1) :
    z≤2^(t+k)*(s-1) := by
  have h₁ := Nat.lt_pow_succ_log_self (by decide : 1<2) z
  rw [←hj,Nat.succ_eq_add_one,←hw,Nat.pow_add _ (k+t),Nat.add_comm k t] at h₁
  exact Nat.le_trans h₁.le (Nat.mul_le_mul_left _ (by omega))

end A211384Rounding
#print axioms A211384Rounding.return_band_power
#print axioms A211384Rounding.return_band_hq
#print axioms A211384Rounding.return_band_dyad
