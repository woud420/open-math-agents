import A211384SixthCombined

/-!
# Almost squarefree shifts at the critical exponent

If X is sufficiently close to H³ in logarithmic height, applying ABC
to Eⁿ(mH−n)^m and Wⁿ(mH+n)^m leaves almost no room for a squarefull
part in either shift. The implicit threshold is kept explicit.
-/

namespace A211384ABC.Twisted
open OAI.NumberTheory.ABC OAI.NumberTheory.ABC.Effective
set_option maxHeartbeats 3000000

variable {H X D A B c f n m T : ℕ}

private theorem log_min (hh : 0<H) (ht : 0<X) :
    L (min (H^3) X) = min (3*L H) (L X) := by
  rw [show 3*L H=L (H^3) by rw [lpow];norm_num]
  rcases le_total (H^3) X with h|h
  · rw [min_eq_left h,min_eq_left (lmono (pow_pos hh _) h)]
  rw [min_eq_right h,min_eq_right (lmono ht h)]

private theorem log_gap {x y z : ℕ} (hx : 0<x) (hy : 0<y)
    (hh : 0<H) (hx' : 0<X) (ht : 0<T)
    (hz : x+y=z) (hc : |L x-L z| ≤ 10*(T:ℝ)^4/min ((H:ℝ)^3) (X:ℝ)) :
    min (3*L H) (L X) ≤ L z-L y+L (10*T^4) := by
  have hz' : 0<z := by omega
  have hi : 0 < min ((H:ℝ)^3) (X:ℝ) := by positivity
  have h₁ : (y:ℝ) ≤ z*(L z-L x) := by
    have h := log_error hx (show x≤z by omega)
    rw [show (z:ℝ)-x=y by
      have ht' : (x:ℝ)+y=z := by exact_mod_cast hz
      linarith] at h
    exact h
  have h₂ := h₁.trans (mul_le_mul_of_nonneg_left
    ((le_abs_self (L z-L x)).trans ((abs_sub_comm (L z) (L x)).trans_le hc)) (Nat.cast_nonneg z))
  rw [←mul_div_assoc] at h₂
  have h₃ := (le_div_iff₀ hi).mp h₂
  have h₄ := lmono (Nat.mul_pos hy (lt_min (pow_pos hh 3) hx'))
    (show y*min (H^3) X ≤ z*(10*T^4) by exact_mod_cast h₃)
  rw [lmul hy (lt_min (pow_pos hh 3) hx'),lmul hz' (Nat.mul_pos (by decide) (pow_pos ht 4)),
    log_min hh hx'] at h₄
  linarith only [h₄]

private theorem log_abc {x z : ℕ} (hx : 0<x) (hz : 0<z)
    (hh : 1<H) (hx' : 0<X) (ht : 0<T)
    (hl : 1000*L (10*T^4)≤L H)
    (hs : 100*L H ≤ 35*L X)
    (ht' : (heightThreshold (1/(10000*T)) : ℝ) ≤ L H)
    (hₓ : L x ≤ 6*T*L H) (hᵥ : L z ≤ 6*T*L H)
    (he : x≠z) (hc : |L x-L z| ≤ 10*(T:ℝ)^4/min ((H:ℝ)^3) (X:ℝ)) :
    min (3*L H) (L X) < L (radical (x*z))+1/500*L H := by
  wlog hw : x<z generalizing x z
  · rw [abs_sub_comm] at hc
    rw [mul_comm x z]
    exact this hz hx hᵥ hₓ he.symm hc (lt_of_le_of_ne (not_lt.mp hw) he.symm)
  obtain ⟨y,hd⟩ := Nat.exists_eq_add_of_le hw.le
  have hy : 0<y := by omega
  have h₁ := log_gap hx hy (Nat.lt_trans Nat.zero_lt_one hh) hx' ht hd.symm hc
  have h₂ : (heightThreshold (1/(10000*T)) : ℝ) ≤ L z-L y := by
    rcases le_total (3*L H) (L X) with h|h
    · rw [min_eq_left h] at h₁
      linarith only [h₁,ht',hl,lpos hh]
    rw [min_eq_right h] at h₁
    linarith only [h₁,ht',hl,lpos hh,hs]
  have h₃ : 1≤(T:ℝ) := by exact_mod_cast ht
  have h₄ : 1/(10000*(T:ℝ)) < 1/2 := by
    exact one_div_lt_one_div_of_lt (by norm_num) (by linarith)
  have h₅ := combined (by positivity) h₄ hx hy hd.symm h₂
  have h₆ : 1/(10000*(T:ℝ))*L z ≤ 1/1000*L H := by
    rw [one_div,inv_mul_le_iff₀ (by positivity)]
    nlinarith only [hᵥ,mul_nonneg (Nat.cast_nonneg (α:=ℝ) T) (lpos hh).le]
  linarith only [h₁,h₅,h₆,hl]

private theorem pair {U V : ℕ}
    (hh : 1<H) (hu : 0<U) (hv : 0<V) (ht : 0<T)
    (hn' : n≤T) (hm' : m≤T)
    (hl : 1000*L (10*T^4)≤L H)
    (hU : L U ≤ 4*L H) (hV : V ≤ 2*T*H) :
    L (U^n*V^m) ≤ 6*T*L H ∧
    1000*L V ≤ 1001*L H := by
  have hh₀ := Nat.lt_trans Nat.zero_lt_one hh
  have h₁ := lmono hv hV
  rw [lmul (Nat.mul_pos (by decide) ht) hh₀] at h₁
  have h₂ := lmono (Nat.mul_pos (by decide : 0<(2:ℕ)) ht) (show 2*T ≤ 10*T^4 by
    nlinarith only [Nat.le_self_pow (by decide : 4≠0) T,Nat.zero_le T])
  have h₃ : 1000*L V ≤ 1001*L H := by linarith only [h₁,h₂,hl]
  refine ⟨?_,h₃⟩
  rw [lmul (pow_pos hu n) (pow_pos hv m),lpow,lpow]
  have hu' : 0≤L U := by simpa [L] using lmono (by decide) (show 1≤U from hu)
  have hv' : 0≤L V := by simpa [L] using lmono (by decide) (show 1≤V from hv)
  have hn₀ : (n:ℝ)≤T := by exact_mod_cast hn'
  have hm₀ : (m:ℝ)≤T := by exact_mod_cast hm'
  nlinarith only [mul_le_mul_of_nonneg_right hn₀ hu',mul_le_mul_of_nonneg_right hm₀ hv',
    mul_le_mul_of_nonneg_left (show L U+L V ≤ 6*L H by linarith only [hU,h₃,lpos hh])
      (Nat.cast_nonneg (α:=ℝ) T)]

private theorem xy (p : Twisted H X D A B c f) (hl : 1000*L 2≤L H) :
    L (A*c^6) ≤ 4*L H ∧ L (B*f^6) ≤ 4*L H := by
  have hx := Nat.lt_trans Nat.zero_lt_one p.pos.1
  have h₁ := lmono p.factors.1 p.heights.2.1
  have h₂ := lmono p.factors.2 p.heights.2.2.2
  rw [lmul (by decide) (Nat.mul_pos p.hd hx),lmul p.hd hx] at h₁ h₂
  obtain ⟨_,h₃,h₄⟩ := p.growth
  constructor <;> linarith only [hl,h₁,h₂,h₃,h₄,lpos p.hh]

/-- Keep the common prime factors of the shifts and the split powers.
The hypotheses on X are those obtained from the early loss estimate. -/
theorem shift_combined (p : Twisted H X D A B c f)
    (hn : 0<n) (hm : 0 < m) (hn' : n≤T) (hm' : m≤T)
    (hh : (2*T)^(2*T+4)<H) (hl : 1000*L (10*T^4)≤L H)
    (ht : (heightThreshold (1/(10000*T)) : ℝ) ≤ L H)
    (h₁ : 999*L H < 334*L X) (h₂ : 332*L X < 1000*L H) :
    40*L ((A*c^6*(B*f^6)).gcd ((m*H-n)*(m*H+n))) < L H ∧
    40*(L (m*H-n)+L (m*H+n)-L (radical ((m*H-n)*(m*H+n)))) < L H ∧
    197*L H < 100*L (radical ((m*H-n)*(m*H+n))) := by
  have hx := Nat.lt_trans Nat.zero_lt_one p.pos.1
  have ht₀ : 0<T := hn.trans_le hn'
  have h₀ : 1000*L 2≤L H := by
    have h₃ := lmono (by decide : 0<2) (show 2≤10*T^4 by
      have h := Nat.one_le_pow 4 T ht₀
      omega)
    linarith only [h₃,hl]
  obtain ⟨hu,hv⟩ := p.xy h₀
  have hh' := p.hh
  have hg := (Nat.le_self_pow (by omega : 2*T+4 ≠ 0) (2*T)).trans_lt hh
  have hn₀ : 0 < m*H-n := Nat.sub_pos_of_lt
    (lt_of_lt_of_le (by omega : n<H) (Nat.le_mul_of_pos_left _ hm))
  have hn₁ : 0 < m*H+n := by omega
  have hbound : m*H+n ≤ 2*T*H := by
    nlinarith only [Nat.mul_le_mul_right H hm',Nat.le_mul_of_pos_right T (by omega : 0<H),hn']
  obtain ⟨h₃,h₅⟩ := pair p.hh p.factors.1 hn₀ ht₀ hn' hm' hl hu
    (by omega : m*H-n ≤ 2*T*H)
  obtain ⟨h₆,h₈⟩ := pair p.hh p.factors.2 hn₁ ht₀ hn' hm' hl hv hbound
  have h₉ := log_abc (Nat.mul_pos (pow_pos p.factors.1 n) (pow_pos hn₀ m))
    (Nat.mul_pos (pow_pos p.factors.2 n) (pow_pos hn₁ m))
    p.hh hx ht₀ hl p.growth.1 ht h₃ h₆ (p.shift_ne hh hn hm hn' hm')
    (p.shift_log hn hm hn' hm' hg.le)
  rw [combined_shift p.factors.1 p.factors.2 hn₀ hn₁ hn hm] at h₉
  have h₁₀ := combined_loss p.factors.1 p.factors.2 hn₀ hn₁
  have h₁₁ := rad_mul (Nat.mul_pos p.factors.1 p.factors.2) (Nat.mul_pos hn₀ hn₁)
  have h₁₂ := rad_mul p.factors.1 p.factors.2
  rcases le_total (3*L H) (L X) with h|h
  · rw [min_eq_left h] at h₉
    refine ⟨?_,?_,?_⟩ <;>
      linarith only [p.rad_height,h₁,h₂,h₅,h₈,h₉,h₀,h₁₀,h₁₁,h₁₂,lpos p.hh]
  rw [min_eq_right h] at h₉
  refine ⟨?_,?_,?_⟩ <;>
    linarith only [p.rad_height,h₁,h₂,h₅,h₈,h₉,h₀,h₁₀,h₁₁,h₁₂,lpos p.hh]

/-- Radical cost for a symmetric pair of shifts of a common multiplier.
The hypotheses on X are those obtained from the early loss estimate. -/
theorem shift_loss (p : Twisted H X D A B c f)
    (hn : 0<n) (hm : 0 < m) (hn' : n≤T) (hm' : m≤T)
    (hh : (2*T)^(2*T+4)<H) (hl : 1000*L (10*T^4)≤L H)
    (ht : (heightThreshold (1/(10000*T)) : ℝ) ≤ L H)
    (h₁ : 999*L H < 334*L X) (h₂ : 332*L X < 1000*L H) :
    40*(L (m*H-n)-L (radical (m*H-n)) + L (m*H+n)-L (radical (m*H+n))) < L H ∧
    197*L H < 100*(L (radical (m*H-n))+L (radical (m*H+n))) := by
  obtain ⟨_,h₃,h₄⟩ := shift_combined p hn hm hn' hm' hh hl ht h₁ h₂
  have hg := (Nat.le_self_pow (by omega : 2*T+4 ≠ 0) (2*T)).trans_lt hh
  have hn₀ : 0 < m*H-n := Nat.sub_pos_of_lt
    (lt_of_lt_of_le (by omega : n<H) (Nat.le_mul_of_pos_left _ hm))
  have hn₁ : 0 < m*H+n := by omega
  constructor <;> linarith only [h₃,h₄,rad_mul hn₀ hn₁]

end A211384ABC.Twisted
