import A211384Track22RecoverRimFull

/-!
# The first candidate one step beyond each of the two integral scales
-/

namespace A211384Rounding.LastFall

variable {n p q z x y i j u v t b d c k l r s w : ℕ}

def CloseSteps (z : ℕ) : Prop :=
  a (2*z+1) = a (2*z)+1 ∧ a (3*z+1) = a (3*z)+1

theorem prime_close (hx : (2*z+1).Prime) (hy : (3*z+1).Prime) (hz : 1 < z) :
    CloseSteps z := by
  constructor
  · simpa only [Nat.add_sub_cancel] using prime_step (prime_iff.mpr hx) (by omega)
  simpa only [Nat.add_sub_cancel] using prime_step (prime_iff.mpr hy) (by omega)

theorem FirstTilt.plus_five (h : FirstTilt n z (2*z+1) (3*z+1)) :
    n = 6*z+5 := by
  have ht := h.tight
  have hf := h.fit
  have hz := h.base
  have h₁ : (2*z+1)*(3*z+1)=(6*z+5)*z+1 := by ring
  rw [h₁] at ht hf
  have h₂ : n ≤ 6*z+5 := by
    by_contra! he
    have hh := Nat.mul_le_mul_right z (show 6*z+5+1 ≤ n by omega)
    rw [Nat.add_mul,Nat.one_mul] at hh
    omega
  have := Nat.lt_of_mul_lt_mul_right
    (by omega : (6*z+5)*z < (n+1)*z)
  omega

theorem FirstTilt.close_total (h : FirstTilt n z (2*z+1) (3*z+1)) (hc : CloseSteps z) :
    a n ≤ Q 2 z*Q 3 z*a z + Q 2 z + Q 3 z := by
  have hh := h.over_limit
  have hz := h.base
  rw [allowanceAt,rimExtra,rimExtra,hc.1,hc.2,Nat.add_sub_cancel_left,Nat.add_sub_cancel_left,
    Nat.mul_one,Nat.mul_one,Nat.mul_one] at hh
  apply Nat.le_of_mul_le_mul_right _ (positive (show 0 < z by omega))
  rw [Nat.add_mul,Nat.add_mul]
  rw [Nat.add_mul] at hh
  omega

end A211384Rounding.LastFall

#print axioms A211384Rounding.LastFall.prime_close
#print axioms A211384Rounding.LastFall.FirstTilt.plus_five
#print axioms A211384Rounding.LastFall.FirstTilt.close_total
