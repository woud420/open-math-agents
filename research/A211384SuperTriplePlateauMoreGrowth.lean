import A211384SuperTriplePlateauMorePower

/-!
# A uniform logarithmic exponent strictly greater than five quarters
-/
namespace SuperGrowth.Triple.Plateau
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 Filter
set_option maxHeartbeats 3500000
set_option maxRecDepth 24000

variable {p q r m n d x y h j t E G C i k : ℕ}


theorem improvement :
    ∃ A B : ℕ, 0 < B ∧ 5*B < 4*A ∧
      ∀ᶠ n : ℕ in atTop, ∀ m : ℕ, m^3 ≤ n^2 → a m^A < a (2*n)^B := by
  obtain ⟨D,hd,hs⟩ := short_factor
  obtain ⟨E,he,hw⟩ := Walk.scales (3*D)
  obtain ⟨J,hJ⟩ := eventually_atTop.mp hs
  obtain ⟨N,hN⟩ := eventually_atTop.mp hw
  refine ⟨5*(E+1),3*(E+1)+E,by omega,by omega,?_⟩
  let T := J+N+1
  filter_upwards [eventually_gt_atTop (a T^(5*(E+1)))] with n hn
  intro m hm
  by_cases hm' : m ≤ T
  · exact ((Nat.pow_le_pow_left (increasing.monotone hm') _).trans_lt hn).trans_le
      ((show n ≤ 2*n by omega).trans ((increasing.id_le _).trans (Nat.le_self_pow (by omega) _)))
  let y := min (2*n) (2*m^2)
  have hy : 4*m^3 ≤ y^2 := by
    unfold y
    rcases le_total (2*n) (2*m^2) with h|h
    · rw [min_eq_left h, mul_pow]
      exact Nat.mul_le_mul_left _ hm
    rw [min_eq_right h, mul_pow, ←pow_mul]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by unfold T at hm'; omega) (by decide))
  have hx : N ≤ y := by
    have hm₀ : 0 < m := by omega
    have ht : m^2 ≤ y^2 := (Nat.pow_le_pow_right hm₀ (by decide : 2 ≤ 3)).trans
      ((Nat.le_mul_of_pos_left _ (by decide : 0 < 4)).trans hy)
    have hh : m ≤ y := le_of_not_gt fun h => ht.not_gt (Nat.pow_lt_pow_left h (by decide))
    unfold T at hm'
    omega
  obtain ⟨u,hu,hv⟩ := hJ m (by unfold T at hm';omega) y hy (min_le_right ..)
  have hl := Nat.pow_lt_pow_left hv (Nat.succ_ne_zero E)
  rw [mul_pow,←pow_mul,←pow_mul] at hl
  apply (hl.trans_le (Nat.mul_le_mul_left _ (hN _ hx _ hu).le)).trans_le
  rw [←pow_add]
  exact Nat.pow_le_pow_left (increasing.monotone (min_le_left ..)) _

end SuperGrowth.Triple.Plateau
#print axioms SuperGrowth.Triple.Plateau.improvement
