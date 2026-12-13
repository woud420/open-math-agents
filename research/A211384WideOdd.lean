import A211384WideABC

/-!
# Odd-power obstruction for squarefree base terms

When A=X^m with m odd and the base X is squarefree, any positive
deficit Q making AQ a square is at least X. For W=X this excludes
the exact case, and at m≥11 the radical alternative is impossible
above the effective threshold.
-/

namespace A211384Wide
open A211384ABC OAI.NumberTheory.ABC Filter
open OMA.S_oeis_a211384
set_option maxHeartbeats 2200000

theorem deficit {X Q m : ℕ} (hx : 0<X) (hs : Squarefree X) (hm : Odd m)
    (he : IsSquare (X^m*Q)) : X∣Q := by
  obtain ⟨j,hj⟩ := hm
  rw [hj,pow_succ,mul_comm 2, pow_mul,mul_assoc] at he
  exact hs.dvd_of_isSquare_mul (cancel_square (pow_pos hx j) he)

theorem exact_cost {p m : ℕ} (hp : 100≤p) (hs : Squarefree (a p))
    (hm : Odd m) (ha : a (p^2)=a p^m) (h : ExactTest p) :
    a p<window p := by
  obtain ⟨u,hu,hl,hh,h₁,h₂⟩ := h
  obtain ⟨_,_,_,h₃,h₄⟩ := bounds hp
  have h₅ := SuperGrowth.increasing (show p*(p-1)<2*(6*u-1) by omega)
  have h₆ := SuperGrowth.increasing (show 2*(6*u-1)<p^2 by omega)
  have h₇ := Nat.sub_pos_of_lt h₆
  have h₈ : IsSquare (a p^m*(a (p^2)-a (2*(6*u-1)))) := by
    nth_rw 1 [←ha]
    exact h₂
  have h₉ := Nat.le_of_dvd h₇ (deficit (pos _ (by omega)) hs hm h₈)
  unfold window
  omega

set_option exponentiation.threshold 10000 in
theorem odd_power_test :
    ∀ᶠ p : ℕ in atTop, ∀ m : ℕ, 11≤ m → Odd m → Squarefree (a p) →
      a (p^2)=a p^m → window p≤a p → GrowthTest p := by
  filter_upwards [radical_test,eventually_ge_atTop 100] with p h hp m hm ho hs ha hw
  rcases h with h|h|h
  · exact h
  · exact False.elim (hw.not_gt (exact_cost hp hs ho ha h))
  have hx := pos p (by omega)
  have h₀ : 0< m := by omega
  have h₁ := Nat.le_of_dvd hx (rad_dvd (a p))
  rw [ha,rad_pow (a p) h₀] at h
  have h₂ := Nat.mul_le_mul (Nat.pow_le_pow_left h₁ 1000) (Nat.pow_le_pow_left hw 4100)
  rw [←pow_add] at h₂
  rw [←pow_mul] at h
  exact ((h.trans_le h₂).not_ge (Nat.pow_le_pow_right hx (by omega))).elim

#print axioms odd_power_test
end A211384Wide
