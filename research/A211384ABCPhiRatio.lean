import A211384ABCPhiShift

/-!
# The exceptional linear forms for a small variable increment
-/

namespace A211384Bridge.Phi
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1
open A211384ABC Filter A211384Composite OAI.NumberTheory.ABC OAI.NumberTheory.ABC.Effective
set_option maxHeartbeats 2400000
set_option exponentiation.threshold 8000

variable {b w t j V X D : ℕ}

theorem determinant_shift (hx : 1<X) (hD : 0<D) (hd₀ : 1000*L D ≤ L X) (ht : 1<t) (hj : 0<j) (hw : 0<w)
    (hb : b+1=t*X) (hw' : w+D*(t-1)=X*j) (hv : (t-1)*(D*V)=w*b)
    (h₀ : (heightThreshold (1/1000):ℝ) ≤ L X/2)
    (h₁ : 20*L (radical V) ≤ 11*L X)
    (h₂ : 26*L j ≤ L X) (h₃ : 26*L t ≤ L X) :
    j=t*(D*(t-1)) := by
  have hx₀ : 0<X := by omega
  have ht₀ : 0<t := by omega
  have h₄ := Nat.mul_le_mul_right X (show 2≤t by omega)
  have hb₁ : X≤b := by omega
  have hb₀ : 0<b := by omega
  have hv₀ := Nat.pos_of_mul_pos_left (show 0<(t-1)*(D*V) by rw [hv];positivity)
  have h₅ : j*b+j=t*w+t*(D*(t-1)) := by
    rw [← Nat.mul_succ, Nat.succ_eq_add_one, hb,← mul_add t,hw'];ring
  have h₆ := lmono hx₀ (hb₁.trans (Nat.le_mul_of_pos_left b hj))
  have he₀ : 0<t-1 := by omega
  have h₇ := lmono (Nat.mul_pos ht₀ (Nat.mul_pos hD he₀))
    (Nat.mul_le_mul_left t (Nat.mul_le_mul_left D (Nat.sub_le t 1)))
  rw [lmul ht₀ (Nat.mul_pos hD he₀),lmul ht₀ (Nat.mul_pos hD ht₀),
    lmul hD he₀,lmul hD ht₀] at h₇
  have hd₁ := lmono he₀ (Nat.sub_le t 1)
  have hd₂ := Nat.pos_of_mul_pos_left hv₀
  have hd₃ := rad_mul hD hd₂
  have hd₄ := rad_le hD
  have h₈ := scale_rad ht hj hb₀ hw hv₀ hv
  have hg := Nat.gcd_pos_of_pos_left w hb₀
  have hg₁ := dvd_mul_of_dvd_right (Nat.gcd_dvd_left b w) j
  have hg₂ := dvd_mul_of_dvd_right (Nat.gcd_dvd_right b w) t
  have h₉ := lpos hx
  rcases lt_trichotomy j (t*(D*(t-1))) with h|h|h
  · have hd : 0<j*b-t*w := by omega
    have h₁₀ := lmono hg (Nat.le_of_dvd hd (Nat.dvd_sub hg₁ hg₂))
    have h₁₁ := lmono hd (show j*b-t*w≤t*(D*(t-1)) by omega)
    rw [lmul ht₀ (Nat.mul_pos hD he₀),lmul hD he₀] at h₁₁
    exact False.elim (too_close (Nat.mul_pos ht₀ hw) (Nat.mul_pos hj hb₀) hd
      (by omega) h₀ h₆ (by linarith only [h₇,h₃,h₁₁,hd₀,hd₁,h₉])
      (by linarith only [h₈,h₁,h₂,h₃,hd₀,hd₁,hd₃,hd₄,h₇,h₁₀,h₁₁,h₉]))
  · exact h
  have hd : 0<t*w-j*b := by omega
  have h₁₀ := lmono hg (Nat.le_of_dvd hd (Nat.dvd_sub hg₂ hg₁))
  have h₁₁ := lmono hd (show t*w-j*b≤j by omega)
  exact False.elim (too_close (Nat.mul_pos hj hb₀) (Nat.mul_pos ht₀ hw) hd
    (by omega) h₀ (h₆.trans (lmono (by positivity) (by omega))) (by linarith only [h₂,h₁₁,h₉])
    (by linarith only [h₈,h₁,h₂,h₃,hd₀,hd₁,hd₃,hd₄,h₁₀,h₁₁,h₉]))

#print axioms determinant_shift
end A211384Bridge.Phi
