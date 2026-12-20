import A211384Track22FiniteGreedyOriginRaisedColumn

/-!
# Paying both thresholds uniformly using the binary length of the base
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

def originCombined (p q z b : Nat) := Nat.lcmUpto b^(z.log2+1)*originGlobal p q z b

theorem origin_combined_log (hq : 0<q) (hz : 129≤z)
    (hu : q≤z) (p b : Nat) : originCombined p q z b ≤ Nat.lcmUpto b^(4*jointLog z) := by
  have h₀ : (q*z).log2≤2*z.log2+1 := by
    have hv := Nat.mul_le_mul_right z hu
    have h₁ := Nat.lt_log2_self (n:=z)
    have h₂ := lt_of_le_of_lt hv (Nat.mul_lt_mul_of_lt_of_lt h₁ h₁)
    rw [←Nat.pow_add] at h₂
    have h₃ := Nat.log2_self_le (Nat.mul_pos hq (by omega : 0<z)).ne'
    have := (Nat.pow_lt_pow_iff_right (by decide : 1<2)).mp (lt_of_le_of_lt h₃ h₂)
    omega
  have h₄ : z.log2≤jointLog z+1 := by
    have ht := Nat.lt_log2_self (n:=z-1)
    have hs := Nat.log2_self_le (by omega : z≠0)
    exact (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp
      (le_trans hs (by unfold jointLog;omega))
  have hl : 7≤jointLog z := by
    have ht := Nat.lt_log2_self (n:=z-1)
    by_contra! he
    unfold jointLog at he
    have := Nat.pow_le_pow_right (by decide : 0<2) (by omega : (z-1).log2+1≤7)
    omega
  unfold originCombined originGlobal
  rw [←Nat.pow_add]
  exact Nat.pow_le_pow_right (Nat.lcmUpto_pos _) (by omega)

end A211384Rounding
#print axioms A211384Rounding.origin_combined_log
