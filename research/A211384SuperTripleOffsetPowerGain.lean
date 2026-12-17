import A211384SuperTripleOffsetGain

/-!
# Power savings for all fixed dilations greater than one
-/
namespace SuperGrowth.Triple.Offset
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 Filter
set_option maxHeartbeats 4000000
variable {p q x y d m n k u v C A D t : ℕ}

theorem ratio_power (hv : 0<v) (k : ℕ) :
    ∀ᶠ y : ℕ in atTop, ∀ x : ℕ, y ≤ x → ∀ n : ℕ, (v+1)*(x*y) ≤ v*n →
      y^k * (a x^2 * a y) < a n^2 := by
  obtain ⟨D,hD,hs⟩ := ratio_gain hv
  obtain ⟨N,hN⟩ := eventually_atTop.mp (superpolynomial (2*D*k*2))
  filter_upwards [hs,eventually_gt_atTop ((N+2)^D)] with y hy ht
  intro x hx n hn
  have hh : ∃ t : ℕ, y < t^D := ⟨y+1,(Nat.lt_succ_self _).trans_le
    (Nat.le_self_pow hD.ne' _)⟩
  let w := Nat.find hh
  have hv : y < w^D := Nat.find_spec hh
  have hl : N+2 < w := lt_of_not_ge fun h =>
    (ht.trans hv).not_ge (Nat.pow_le_pow_left h _)
  have hu : (w-1)^D ≤ y := le_of_not_gt (Nat.find_min hh (show w-1<w by omega))
  have ht₀ := hy x hx n hn (w-1) (by omega) hu
  have h₁ : y < (w-1)^(2*D) := by
    rw [pow_mul]
    exact hv.trans_le (Nat.pow_le_pow_left (by nlinarith [Nat.sub_add_cancel (show 1 ≤ w by omega)]) _)
  have h₂ := Nat.pow_le_pow_left (Nat.pow_le_pow_left h₁.le k) 2
  rw [←pow_mul (w-1) (2*D) k, ←pow_mul (w-1)] at h₂
  have h₃ := h₂.trans (hN (w-1) (by omega)).le
  have h₄ := (Nat.mul_le_mul_right _ h₃).trans_lt ht₀
  rw [←mul_pow, show 4=2*2 by decide, pow_mul (a n)] at h₄
  exact lt_of_not_ge fun h => h₄.not_ge (Nat.pow_le_pow_left h _)

end SuperGrowth.Triple.Offset
#print axioms SuperGrowth.Triple.Offset.ratio_power
