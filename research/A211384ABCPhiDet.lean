import A211384ABCPhiSplit

/-!
# Small divisors of the fourth-power quotients

The radical of either quotient is at most X^(11/20) at cubic
height. Applying the effective abc bound to two almost proportional
linear factors forces their determinant to vanish.
-/

namespace A211384Bridge.Phi
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1
open A211384ABC Filter A211384Composite OAI.NumberTheory.ABC OAI.NumberTheory.ABC.Effective
set_option maxHeartbeats 2000000
set_option exponentiation.threshold 8000

variable {b w t j V X : ℕ}

theorem fourth_rad {i u : ℕ} (hi : 0< i) (hu : 0<u) (he : V=i^4*u)
    (h : 33 * L V ≤ 68 * L X) (h' : 40 * L u ≤ L X)
    (hx : 1<X) : 20*L (radical V) ≤ 11*L X := by
  have h₀ := rad_mul (pow_pos hi 4) hu
  rw [rad_pow i (by decide),←he] at h₀
  rw [he,lmul (pow_pos hi _) hu,lpow] at h
  norm_num at h
  linarith only [h₀,h,h',rad_le hi,rad_le hu,lpos hx]

theorem too_close {x y d : ℕ} (hx : 0<x) (_hy : 0<y) (hd : 0<d)
    (he : x+d=y) (ht : (heightThreshold (1/1000):ℝ) ≤ L X/2)
    (hh : L X≤L y) (h₀ : 25*L d ≤ 2*L X)
    (h₁ : 4*(L (radical x)+L (radical y)) ≤ 3*L X) : False := by
  have := lmono hd (show d≤y by omega)
  have hl : 0≤L d := Real.log_nonneg (by exact_mod_cast hd)
  have h := difference (by norm_num : (0:ℝ)<1/1000) (by norm_num)
    hx hd he (by linarith)
  linarith only [h,hh,h₀,h₁,hl]

theorem determinant (hx : 1<X) (ht : 1<t) (hj : 0<j) (hw : 0<w)
    (hb : b+1=t*X) (hw' : w+(t-1)=X*j) (hv : (t-1)*V=w*b)
    (h₀ : (heightThreshold (1/1000):ℝ) ≤ L X/2)
    (h₁ : 20*L (radical V) ≤ 11*L X)
    (h₂ : 25*L j ≤ L X) (h₃ : 25*L t ≤ L X) :
    j=t*(t-1) := by
  have hx₀ : 0<X := by omega
  have ht₀ : 0<t := by omega
  have h₄ := Nat.mul_le_mul_right X (show 2≤t by omega)
  have hb₁ : X≤b := by omega
  have hb₀ : 0<b := by omega
  have hv₀ := Nat.pos_of_mul_pos_left (show 0<(t-1)*V by rw [hv];positivity)
  have h₅ : j*b+j=t*w+t*(t-1) := by
    rw [← Nat.mul_succ, Nat.succ_eq_add_one, hb,← mul_add,hw'];ring
  have h₆ := lmono hx₀ (hb₁.trans (Nat.le_mul_of_pos_left b hj))
  have h₇ := lmono (Nat.mul_pos ht₀ (show 0<t-1 by omega)) (Nat.mul_le_mul_left t (Nat.sub_le t 1))
  rw [←sq t,lpow] at h₇
  norm_num at h₇
  have h₈ := scale_rad ht hj hb₀ hw hv₀ hv
  have hg := Nat.gcd_pos_of_pos_left w hb₀
  have hg₁ := dvd_mul_of_dvd_right (Nat.gcd_dvd_left b w) j
  have hg₂ := dvd_mul_of_dvd_right (Nat.gcd_dvd_right b w) t
  have h₉ := lpos hx
  rcases lt_trichotomy j (t*(t-1)) with h|h|h
  · have hd : 0<j*b-t*w := by omega
    have h₁₀ := lmono hg (Nat.le_of_dvd hd (Nat.dvd_sub hg₁ hg₂))
    have h₁₁ := lmono hd (show j*b-t*w≤t*(t-1) by omega)
    exact False.elim (too_close (Nat.mul_pos ht₀ hw) (Nat.mul_pos hj hb₀) hd
      (by omega) h₀ h₆ (by linarith only [h₇,h₃,h₁₁])
      (by linarith only [h₈,h₁,h₂,h₃,h₇,h₁₀,h₁₁,h₉]))
  · exact h
  have hd : 0<t*w-j*b := by omega
  have h₁₀ := lmono hg (Nat.le_of_dvd hd (Nat.dvd_sub hg₂ hg₁))
  have h₁₁ := lmono hd (show t*w-j*b≤j by omega)
  exact False.elim (too_close (Nat.mul_pos hj hb₀) (Nat.mul_pos ht₀ hw) hd
    (by omega) h₀ (h₆.trans (lmono (by positivity) (by omega))) (by linarith only [h₂,h₁₁,h₉])
    (by linarith only [h₈,h₁,h₂,h₃,h₁₀,h₁₁,h₉]))

#print axioms determinant
end A211384Bridge.Phi
