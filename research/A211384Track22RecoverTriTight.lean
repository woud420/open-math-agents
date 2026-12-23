import A211384Track22RecoverTriPrice

/-!
# The only way the whole drop at three times a prime can reach four
-/

namespace A211384Rounding.LastFall

variable {n p q z x y i j u v t b d c k l r s w : ℕ}

theorem tri_last_digit (hr : 0 < r) (hd : r < s) (hg : r+3 ≤ v)
    (hh : (s-r)*v < 4*s) :
    s ≤ r+3 ∨ (s=r+4 ∧ v=r+3) ∨ r ≤ 4 := by
  by_cases hv : r+4 ≤ v
  · have := tri_max hd hv hh
    omega
  have : v=r+3 := by omega
  subst v
  rw [Nat.mul_add,Nat.sub_mul,Nat.sub_mul] at hh
  have := Nat.mul_le_mul_right r hd.le
  have := Nat.mul_le_mul_right 3 hd.le
  by_cases hs : s ≤ r+4
  · omega
  have ht := Nat.sub_add_cancel hd.le
  have hh' := Nat.mul_le_mul_right (r-1) (by omega : r+5 ≤ s)
  rw [Nat.mul_sub,Nat.mul_sub,Nat.add_mul,Nat.mul_one,Nat.mul_one] at hh'
  have := Nat.mul_le_mul_left r hr
  rw [Nat.mul_one] at this
  omega

end A211384Rounding.LastFall

#print axioms A211384Rounding.LastFall.tri_last_digit
