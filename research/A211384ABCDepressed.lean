import A211384ABCDifference

/-!
# Exclusion of small errors at a cube near a sixth power
-/

namespace A211384ABC
open OAI.NumberTheory.ABC OAI.NumberTheory.ABC.Effective

set_option maxHeartbeats 2200000

theorem no_cube {T H M u v D J C R X : ℕ}
    (hh : 1 < H) (h₀ : H ≤ T) (hm : M^25 ≤ H)
    (hu : 0 < u) (hv : 0 < v) (hu' : u ≤ M) (hv' : v ≤ M)
    (hd : 0 < D) (hj : 0 < J) (hD : D^10 < H) (hJ : J^10 < H)
    (hc : 0 < C) (hC : C^6 ≤ 2*D*X) (hx : 0 < X) (hl : X^32 < H^100)
    (hr : 0 < R) (hR : R ≤ 200*M^3*D*H)
    (ht : (heightThreshold (1/1000) : ℝ) ≤ L H) (hb : 5000*L 2 ≤ L H)
    (he : T^3=54*u^2*v*(J*C^6)+R) : False := by
  have hp : 0 < H := by omega
  have hp' : 0 < T := hp.trans_le h₀
  have hm' : 0 < M := hu.trans_le hu'
  have h₁ := lmono (pow_pos hm' 25) hm
  have h₂ := lmono (pow_pos hd 10) hD.le
  have h₃ := lmono (pow_pos hj 10) hJ.le
  have h₄ := lmono (pow_pos hc 6) hC
  have h₅ := lmono (pow_pos hx 32) hl.le
  have h₆ := lmono hr hR
  have h₇ := lmono (by decide : 0 < 54) (by decide : 54 ≤ (2:ℕ)^6)
  have h₈ := lmono (by decide : 0 < 200) (by decide : 200 ≤ (2:ℕ)^8)
  rw [lmul (by positivity) hx,lmul (by decide) hd] at h₄
  rw [lmul (by positivity) hp,lmul (by positivity) hd,lmul (by decide) (pow_pos hm' 3)] at h₆
  simp only [lpow] at h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈
  norm_num at h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈
  have hl' := lmono hp h₀
  have hp₂ := lpos (by decide : 1 < (2:ℕ))
  have ht' : (heightThreshold (1/1000) : ℝ) ≤ L (T^3) - L R := by
    rw [lpow]
    norm_num
    linarith only [ht,hb,hp₂,h₁,h₂,h₆,h₈,hl']
  have h := difference (by norm_num) (by norm_num) (by positivity) hr he.symm ht'
  have h₉ := rad_mul (Nat.mul_pos hj (pow_pos hc 6)) (Nat.mul_pos (by positivity : 0 < 54*u^2) hv)
  rw [mul_comm (J*C^6)] at h₉
  have h₁₀ := rad_mul hj (pow_pos hc 6)
  have h₁₁ := rad_mul (show 0 < 54*u^2 by positivity) hv
  have h₁₂ := rad_mul (by decide : 0 < (54:ℕ)) (pow_pos hu 2)
  rw [rad_pow C (by decide)] at h₁₀
  rw [rad_pow u (by decide)] at h₁₂
  rw [lpow,rad_pow T (by decide)] at h
  norm_num at h
  linarith only [h,hb,hp₂,h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈,h₉,h₁₀,h₁₁,h₁₂,hl',
    lmono hu hu',lmono hv hv',rad_le hj,rad_le hc,rad_le hv,rad_le hu,rad_le hp',
    rad_le (by decide : 0 < (54:ℕ))]

end A211384ABC
