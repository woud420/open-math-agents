import A211384Track22FiniteGreedyOriginRaisedRates

/-!
# The total price remains below the square root of the preceding term
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem Prior.origin_combined_rate (h : Prior n) (p : Nat) (hq : 0<q) (hu' : q≤z) (hz' : 129≤z) (hn : z≤n) (hz : 1<z) (hh : 72≤jointBits z) :
    (originRate z^(primeRows z).card*originCombined p q z (originRateCut z))^2≤a (z-1) := by
  have hl : jointLog z=Nat.log 2 (z-1) := Nat.log2_eq_log_two
  have hu : jointBits z=Nat.log 2 (jointLog z)+1 := by rw [jointBits,Nat.log2_eq_log_two]
  have ho := h.dilation_log (by omega : z-1<n) hl hu (by omega)
  have hv := origin_rate_bound (origin_row_count hz (by omega))
    (Nat.div_mul_le_self _ _) (Nat.div_mul_le_self _ _)
    (Nat.le_refl (4*jointLog z))
  by_contra! hw
  have hm := Nat.pow_lt_pow_left hw (by omega : 352*jointBits z≠0)
  apply Nat.not_lt_of_ge ho (lt_of_lt_of_le hm ?_)
  apply le_trans (Nat.pow_le_pow_left (Nat.pow_le_pow_left (Nat.mul_le_mul_left _
    (le_trans (origin_combined_log hq hz' hu' p _) (Nat.pow_le_pow_left (tie_lcm_limit (originRateCut z)) _))) _) _)
  rw [originRate,←Nat.pow_mul 2 _,←Nat.pow_mul 2 _,←Nat.pow_add,←Nat.pow_mul 2 _,←Nat.pow_mul 2 _]
  exact Nat.pow_le_pow_right (by decide) hv

end A211384Rounding
#print axioms A211384Rounding.Prior.origin_combined_rate
