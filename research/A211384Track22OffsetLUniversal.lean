import A211384Track22OffsetLPeakBound
import A211384Track22OffsetLShort

/-!
# Polynomial bounds at every base, without a strictness requirement at earlier products
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}

set_option exponentiation.threshold 2100006 in
theorem Peak.offset_all_bases (h : Peak p q z) (hl : p≤q) :
    p < max (6*z) 10000000000 ^ 2100006 := by
  by_cases hz : 24≤z
  · exact h.offset_absolute hz hl
  have hi := h.offset_small_bound (by omega)
  let v := max (6*z) 10000000000
  have hv : 10000000000≤v := Nat.le_max_right ..
  have hm := Nat.pow_le_pow_right (by omega : 0<v) (by decide : 1≤2100006)
  rw [Nat.pow_one] at hm
  exact Nat.lt_of_lt_of_le (by omega : p<v) hm

set_option exponentiation.threshold 2100006 in
theorem Prior.offset_all_bases (h : Prior (p*q*z)) (hz : 1<z)
    (hp : max (6*z) 10000000000 ^ 2100006 ≤ p) (hl : p≤q) :
    Q p z < Q p (q*z) := by
  let v := max (6*z) 10000000000
  have hv : 10000000000≤v := Nat.le_max_right ..
  have hm : 6*z≤v := Nat.le_max_left ..
  have hx := Nat.pow_le_pow_right (by omega : 0<v) (by decide : 1≤2100006)
  rw [Nat.pow_one] at hx
  have hy : v≤p := Nat.le_trans hx hp
  by_cases hu : z<24
  · exact h.offset_small_bound hz hu (by omega) (by omega)
  have h₁ : 4*v^600000≤p := by
    have ht : 4*v^600000≤v^600001 := by
      rw [show v^600001=v*v^600000 from @Nat.pow_succ' v 600000]
      exact Nat.mul_le_mul_right _ (by omega)
    exact Nat.le_trans ht (Nat.le_trans (Nat.pow_le_pow_right (by omega) (by decide)) hp)
  have h₂ : 4*v^600000*(576*(5*v^300000*z)^5)≤q := by
    rw [offset_expand]
    refine Nat.le_trans ?_ (Nat.le_trans hp hl)
    change _ ≤ v^2100006
    rw [show v^2100006=v^6*v^2100000 from Nat.pow_add v 6 2100000,
      show v^6=v*v^5 from @Nat.pow_succ' v 5]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul (by omega)
      (Nat.pow_le_pow_left (by omega) _))
  exact h.offset_barrier (by omega) hm hv h₁ h₂ (by omega)

end A211384Rounding
#print axioms A211384Rounding.Peak.offset_all_bases
#print axioms A211384Rounding.Prior.offset_all_bases
