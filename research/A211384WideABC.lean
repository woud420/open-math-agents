import A211384WideTwistWidth
import A211384ABCDifference

/-!
# A small nonzero square approximation forces radical mass

For all sufficiently large A with W tiny compared with A, a square
within 4W² of an auxiliary multiple of A forces a substantial
radical in A itself. Here the threshold is the effective one from
OpenAI Math. No lower growth hypothesis on the sequence enters.
-/

namespace A211384Wide
open A211384ABC OAI.NumberTheory.ABC OAI.NumberTheory.ABC.Effective Filter
open OMA.S_oeis_a211384
set_option maxHeartbeats 2000000

theorem radical_near {A W : ℕ}
    (hA : 0<A) (hW : 4≤W) (ht : (heightThreshold (1/1000):ℝ) ≤ L A/2)
    (h : NearSquare A W) : A^499 < (radical A)^1000 * W^4100 := by
  obtain ⟨m,T,E,hm,hm',hT,hE,hE',he⟩ := h
  have h₀ := lmono hm hm'
  have h₁ := lmono hE hE'
  have h₂ := lmono (by decide : 0<4) hW
  have h₃ := rad_mul hm hA
  have hw : 0<W := by omega
  have h₄ : 0≤L m := Real.log_nonneg (by exact_mod_cast hm)
  have h₅ := lpos (show 1<W by omega)
  have h₆ : 0≤L (radical A) := Real.log_nonneg (by exact_mod_cast rad_pos hA)
  rw [lmul (by decide) hw] at h₀
  rw [lmul (by decide) (by positivity),lpow] at h₁
  norm_num at h₁
  have hlog : 499 * L A < 1000 * L (radical A) + 4100 * L W := by
    by_contra! hn
    have hη : (heightThreshold (1/1000):ℝ) ≤ L (m*A)-L E := by
      rw [lmul hm hA]
      linarith only [ht,h₁,h₂,h₄,h₅,h₆,hn]
    rcases he with he|he
    · have h₇ := lmono (Nat.mul_pos hm hA) (show m*A≤T^2 by omega)
      have h₈ := difference (by norm_num : (0:ℝ)<1/1000) (by norm_num)
        (Nat.mul_pos hm hA) hE he (by linarith only [hη,h₇])
      rw [rad_pow T (by decide),lpow] at h₈
      rw [lmul hm hA,lpow] at h₇
      norm_num at h₇ h₈
      linarith only [h₀,h₁,h₂,h₃,h₄,h₇,h₈,rad_le hm,rad_le hT,hn]
    have h₇ := lmono (pow_pos hT 2) (show T^2≤ m*A by omega)
    have h₈ := difference (by norm_num) (by norm_num) (pow_pos hT 2) hE he hη
    rw [rad_pow T (by decide),lmul hm hA] at h₈
    rw [lpow,lmul hm hA] at h₇
    norm_num at h₇ h₈
    linarith only [h₀,h₁,h₂,h₃,h₄,h₇,h₈,rad_le hm,rad_le hT,hn]
  by_contra! he
  have h₇ := lmono (Nat.mul_pos (pow_pos (rad_pos hA) 1000) (pow_pos hw 4100)) he
  have hm₀ := rad_pos hA
  rw [lmul (by positivity) (by positivity),lpow,lpow,lpow] at h₇
  norm_num at h₇
  exact hlog.not_ge h₇

theorem radical_test :
    ∀ᶠ p : ℕ in atTop, GrowthTest p ∨ ExactTest p ∨
      a (p^2)^499 < (radical (a (p^2)))^1000 * window p^4100 := by
  have h₀ : Tendsto (fun p : ℕ => p^2) atTop atTop :=
    tendsto_atTop_mono (fun _ => Nat.le_self_pow (by decide : 2≠0) _) tendsto_id
  filter_upwards [eventually_ge_atTop (2^1330),
    (A211384Wide.L_atTop.comp h₀).eventually (eventually_ge_atTop
      (2*(heightThreshold (1/1000):ℝ)))] with p hp ht
  have hp₀ : 4≤p := by omega
  rcases twist_width hp with h|h|h
  · exact .inl h
  · have hw : 4≤window p := by
      have h₁ := SuperGrowth.increasing.add_le_nat p (p*(p-1))
      rw [show p+p*(p-1)=p^2 by rw [Nat.mul_sub,mul_one,sq]; exact Nat.add_sub_of_le (Nat.le_mul_of_pos_left _ (by omega))] at h₁
      unfold window
      omega
    change 2*(heightThreshold (1/1000):ℝ)≤L (a (p^2)) at ht
    exact .inr (.inr (radical_near (A211384BoxUpper.pos _ (by positivity)) hw
      (by linarith only [ht]) h))
  exact .inr (.inl h)

#print axioms radical_test
end A211384Wide
