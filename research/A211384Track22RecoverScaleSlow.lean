import A211384Track22RecoverScalePower
import A211384Track22RecoverChainUpper

/-!
# A superlinear lower bound in every sufficiently large slow loss
-/

namespace A211384Rounding.LastFall

variable {n p q z x y i j u v t b d c k l r s w : ℕ}

open Filter

theorem scale_slow (c : ℕ) :
    ∀ᶠ z : ℕ in atTop, ∀ n q, SlowLoss n z q → c*z^6 < Q 2 z^5 := by
  let d := 4^5*c
  obtain ⟨t,ht⟩ := eventually_atTop.mp (scale_double (d*5^3))
  filter_upwards [eventually_ge_atTop (4*(t+3))] with z hz
  intro n q h
  have hb := h.first.binary.1
  have hw := h.wide
  have hu := ht (z/4) (by omega) _ _ _ _ h.first (by omega)
  have hl := Nat.le_sqrt.mp (h.root_quarter (by omega : 2 < z/4) (by omega))
  have he : d*z^3 < Q 2 (z/4)^5 := by
    rw [Nat.mul_assoc,←Nat.mul_pow] at hu
    exact lt_of_le_of_lt (Nat.mul_le_mul_left d (Nat.pow_le_pow_left
      (by omega : z ≤ 5*(z/4)) _)) hu
  apply Nat.lt_of_mul_lt_mul_left (a:=4^5)
  calc
    _ = d*(z^3)^2 := by unfold d;ring
    _ ≤ (d*z^3)^2 := by
      rw [Nat.mul_pow]
      exact Nat.mul_le_mul_right _ (Nat.le_self_pow (by decide) _)
    _ < (Q 2 (z/4)^5)^2 := Nat.pow_lt_pow_left he (by decide)
    _ = (Q 2 (z/4)*Q 2 (z/4))^5 := by ring
    _ ≤ (4*Q 2 z)^5 := Nat.pow_le_pow_left hl _
    _ = _ := Nat.mul_pow _ _ _

theorem scale_superlinear (c : ℕ) :
    ∀ᶠ z : ℕ in atTop, ∀ n q, SlowLoss n z q → c*z < Q 2 z := by
  filter_upwards [scale_slow (c^5)] with z hz
  intro n q h
  have hh := h.high
  apply (Nat.pow_lt_pow_iff_left (by decide : 5 ≠ 0)).mp
  rw [Nat.mul_pow]
  exact (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right
    (by omega : 0 < z) (by decide : 5 ≤ 6))).trans_lt (hz n q h)

end A211384Rounding.LastFall

#print axioms A211384Rounding.LastFall.scale_slow
#print axioms A211384Rounding.LastFall.scale_superlinear
