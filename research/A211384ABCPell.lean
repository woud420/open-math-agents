import A211384ABCCubic

/-!
# Simple primes in a Pell equation

For U F² + N = V G² with U,V,N ≤ P⁴, apply effective abc to the
triple divided by its gcd. Taking logs and eliminating G via V G²
shows that for large F the radical of F loses at most a factor
F^(1/500) P¹². The product of the primes of multiplicity exactly one
in F loses at most F^(1/250) P²⁴.
-/

namespace A211384ABC
open OAI.NumberTheory.ABC OAI.NumberTheory.ABC.Effective

set_option maxHeartbeats 1600000
set_option exponentiation.threshold 70000

private theorem pell_log {U V N F G P : ℕ}
    (hu : 0<U) (hv : 0<V) (hn : 0<N) (hf : 0<F) (hg : 0<G)
    (he : U*F^2+N = V*G^2)
    (hu' : U ≤ P^4) (hv' : V ≤ P^4) (hn' : N ≤ P^4)
    (ht : 2*(heightThreshold (1/1000) : ℝ) ≤ L (V*G^2)) :
    998*L F ≤ 1000*L (radical F) + 12000*L P ∧
    996*L F ≤ 1000*L (mass F 1 1) + 24000*L P := by
  have h₀ := lmono hu hu'
  have h₁ := lmono hv hv'
  have h₂ := lmono hn hn'
  rw [lpow] at h₀ h₁ h₂
  norm_num at h₀ h₁ h₂
  have h₃ := lmono (Nat.mul_pos hu (pow_pos hf 2))
    (show U*F^2 ≤ V*G^2 by omega)
  have h₄ := lmul hv (pow_pos hg 2)
  rw [lmul hu (pow_pos hf _),lpow] at h₃
  rw [lpow] at h₄
  norm_num at h₃ h₄
  have h₅ : 0 ≤ L U := by
    simpa [L] using lmono (by decide : 0 < 1) (show 1 ≤ U from hu)
  have h₆ : 0 ≤ L P := by linarith only [h₅,h₀]
  by_cases h : L (V*G^2) < 2*L N
  · have h₇ : 0 ≤ L (radical F) := by
      simpa [L] using lmono (by decide : 0 < 1) (show 1 ≤ radical F from rad_pos hf)
    have h₈ : 0 ≤ L (mass F 1 1) := by
      simpa [L] using lmono (by decide : 0 < 1) (show 1 ≤ mass F 1 1 from mass_pos ..)
    constructor <;> linarith only [h,h₂,h₃,h₅,h₆,h₇,h₈]
  have ht' : (heightThreshold (1/1000) : ℝ) ≤ L (V*G^2) - L N := by linarith only [ht,h]
  have hm := Nat.mul_pos (Nat.mul_pos hu hn) hv
  have h₁₀ := abc_cubic (by norm_num : (0:ℝ) < 1/1000) (by norm_num)
    (Nat.mul_pos hu (pow_pos hf 2)) hn
    (Nat.mul_pos hf hg) hm (by decide : 0 < 1)
    he (Nat.le_of_dvd hn (Nat.gcd_dvd_right ..)) (k:=2) (dvd_of_eq (by ring)) ht'
  rw [lmul (Nat.mul_pos hu hn) hv,lmul hu hn,show L 1 = 0 by simp [L]] at h₁₀
  have h₁₁ := rad_mul hf hg
  have h₁₂ := rad_le hg
  have h₁₃ := mass_estimate (A:=F) (B:=1) (X:=1) (Y:=1) hf (by decide) (by simp) 1
  rw [gain,mul_one,mul_one,show L (radical 1) = 0 by simp [radical,L]] at h₁₃
  norm_num at h₁₃
  constructor <;> linarith only [h₀,h₁,h₂,h₃,h₄,h₁₀,h₁₁,h₁₂,h₁₃]

theorem pell_estimate {U V N F G P : ℕ}
    (hu : 0<U) (hv : 0<V) (hn : 0<N) (hf : 0<F) (hg : 0<G)
    (he : U*F^2+N = V*G^2)
    (hu' : U ≤ P^4) (hv' : V ≤ P^4) (hn' : N ≤ P^4)
    (ht : 2*(heightThreshold (1/1000) : ℝ) ≤ L (V*G^2)) :
    F^998 ≤ (radical F)^1000 * P^12000 ∧ F^996 ≤ mass F 1 1 ^ 1000 * P^24000 := by
  have hp : 0 < P := by
    by_contra! h
    simp [Nat.eq_zero_of_le_zero h] at hu'
    omega
  obtain ⟨h₁,h₂⟩ := pell_log hu hv hn hf hg he hu' hv' hn' ht
  constructor
  · by_contra! h
    have h₃ := Real.log_lt_log
      (show (0:ℝ) < ((radical F)^1000*P^12000:ℕ) by
        exact_mod_cast (Nat.mul_pos (pow_pos (rad_pos hf) 1000) (pow_pos hp 12000)))
      (show (((radical F)^1000*P^12000:ℕ):ℝ) < (F^998:ℕ) by exact_mod_cast h)
    change L ((radical F)^1000*P^12000) < L (F^998) at h₃
    rw [lmul (pow_pos (rad_pos hf) _) (pow_pos hp _),lpow,lpow,lpow] at h₃
    norm_num at h₃
    exact h₁.not_gt h₃
  by_contra! h
  have h₃ := Real.log_lt_log
    (show (0:ℝ) < (mass F 1 1^1000*P^24000:ℕ) by
      exact_mod_cast (Nat.mul_pos (pow_pos (mass_pos F 1 1) 1000) (pow_pos hp 24000)))
    (show ((mass F 1 1^1000*P^24000:ℕ):ℝ) < (F^996:ℕ) by exact_mod_cast h)
  change L (mass F 1 1^1000*P^24000) < L (F^996) at h₃
  rw [lmul (pow_pos (mass_pos ..) _) (pow_pos hp _),lpow,lpow,lpow] at h₃
  norm_num at h₃
  exact h₂.not_gt h₃

end A211384ABC

#print axioms A211384ABC.pell_estimate
