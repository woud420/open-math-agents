import A211384CompositeResidual

/-!
# A seventh-to-ninth power estimate in the mixed Pell case

The quotient n is at most a constant times k⁴/Y³. Factoring the
nonzero residual from the quadratic approximation yields t ≪ m n²,
so that Y ≪ k n². Together these estimates give Y⁷ ≪ k⁹.
-/

namespace A211384Composite.Pell
set_option maxHeartbeats 3000000
variable {Y k c t m n : ℤ}

private theorem upper_n (hY : 10^45≤Y) (hc : 1≤c) (hc' : c≤3)
    (hk : 1≤k) (hk' : 10^45*k≤Y) (ht : 1≤t) (ht' : t*Y≤6*k^2)
    (hm : 1 ≤ m) (hm' : m*Y≤k*t)
    (he : (k-36)*n=7*m^2+336*m*t+40992*m*c+175616*c*t) :
    1≤n ∧ 10^31*n ≤ m ∧ n*Y^3≤50400000*k^4 := by
  have h₀ : 0<Y := by omega
  have ht₀ : 0 < t := by omega
  have hm₀ : 0 < m := by omega
  have hk₀ : 0<k := by omega
  have h₄ : m≤t := by
    apply le_of_mul_le_mul_right _ h₀
    nlinarith only [hm',mul_le_mul_of_nonneg_right
      (show k≤Y by omega) ht₀.le]
  have h₅ : 72≤k := by
    by_contra! h
    have h₆ := mul_le_mul h.le h.le hk₀.le (by decide : (0:ℤ)≤72)
    nlinarith only [h₆,ht',mul_le_mul_of_nonneg_right ht h₀.le,hY]
  have hn : 0 < n := pos_of_mul_pos_right
    (show 0<(k-36)*n by rw [he];positivity) (by omega)
  have h₇ : k*n≤1400000*(m*t) := by
    have hL := mul_le_mul_of_nonneg_left h₄ hm₀.le
    have hM := mul_le_mul_of_nonneg_left hc' hm₀.le
    have hN := mul_le_mul_of_nonneg_right hc' ht₀.le
    nlinarith only [he,hL,hM,hN,mul_le_mul_of_nonneg_left ht hm₀.le,
      mul_le_mul_of_nonneg_right hm ht₀.le,hm,mul_le_mul_of_nonneg_right h₅ hn.le]
  have h₈ : n*Y≤8400000*m*k := by
    apply le_of_mul_le_mul_left _ hk₀
    nlinarith only [mul_le_mul_of_nonneg_right h₇ h₀.le,
      mul_le_mul_of_nonneg_left ht' hm₀.le]
  refine ⟨by omega,?_,?_⟩
  · apply le_of_mul_le_mul_right _ hk₀
    nlinarith only [h₈,mul_le_mul_of_nonneg_right hk' hn.le,mul_pos hm₀ hk₀]
  have h₉ : m*Y^2 ≤ 6*k^3 := by
    nlinarith only [mul_le_mul_of_nonneg_right hm' h₀.le,
      mul_le_mul_of_nonneg_left ht' hk₀.le]
  nlinarith only [mul_le_mul_of_nonneg_right h₈ (sq_nonneg Y),
    mul_le_mul_of_nonneg_right h₉ hk₀.le]

private theorem lower_n (hc : 1≤c) (hc' : c≤3) (ht : 1≤t)
    (hn : 1≤n) (hn' : 10^31*n ≤ m)
    (he : (1728*c*(112*n*t)+estimate c m n)*
      (1728*c*(112*n*t)-estimate c m n-1728*c*coefficient c m n) = residue c m n) :
    t ≤ 10^21*m*n^2 := by
  have hn₀ : 0<n := by omega
  have ht₀ : 0<t := by omega
  have hm₀ : 0 < m := by omega
  obtain ⟨hr,hr'⟩ := remainder_bounds hc hc' hn hn'
  have h₁ : 0≤estimate c m n := by
    unfold estimate
    nlinarith only [mul_le_mul_of_nonneg_right hc (mul_pos hm₀ hn₀).le,
      mul_le_mul_of_nonneg_right (show n ≤ m by omega) hn₀.le,
      mul_nonneg (sq_nonneg c) hn₀.le,sq_nonneg n]
  have h₂ : n*t≤1728*c*(112*n*t)+estimate c m n := by
    nlinarith only [h₁,mul_pos hn₀ ht₀,mul_le_mul_of_nonneg_right hc (mul_pos hn₀ ht₀).le]
  have h₃ : 1728*c*(112*n*t)+estimate c m n ∣ |residue c m n| := by
    rcases le_total 0 (residue c m n) with h|h
    · rw [abs_of_nonneg h,←he]
      exact dvd_mul_right ..
    rw [abs_of_nonpos h,←he,dvd_neg]
    exact dvd_mul_right ..
  have h₄ := (h₂.trans (Int.le_of_dvd hr h₃)).trans hr'
  apply le_of_mul_le_mul_left _ hn₀
  nlinarith only [h₄]

theorem small_ninth (hY : 10^45≤Y) (hc : 1≤c) (hc' : c≤3)
    (hk : 1≤k) (hk' : 10^45*k≤Y) (h₁ : first Y k c t)
    (h₂ : second Y k c t m) (h₃ : third Y k c t m) :
    Y^7 ≤ 10^37*k^9 := by
  have hy : 100000000≤Y := by omega
  have hk₁ : 10000000*k≤Y := by omega
  obtain ⟨hk₄,ht,ht'⟩ := first_bound hy hc hc' hk hk₁ h₁
  obtain ⟨hm,hm'⟩ := second_bound hy hc hc' hk₄ hk₁ ht ht' h₂
  obtain ⟨n,he,he'⟩ := quadratic h₂ h₃
  obtain ⟨hn,hn',hn''⟩ := upper_n hY hc hc' hk hk' ht ht' hm hm' he
  have h₄ := lower_n hc hc' ht hn hn' he'
  have h₅ : Y≤10^21*k*n^2 := by
    apply le_of_mul_le_mul_left _ (by omega : 0 < t)
    nlinarith only [mul_le_mul_of_nonneg_right h₄ (show 0≤Y by omega),
      mul_le_mul_of_nonneg_right hm' (sq_nonneg n)]
  have h₆ := mul_le_mul hn'' hn'' (by positivity) (by positivity)
  nlinarith only [mul_le_mul_of_nonneg_right h₅ (show 0≤Y^6 by positivity),
    mul_le_mul_of_nonneg_left h₆ (show 0≤k by omega),pow_pos (show 0<k by omega) 9]

end A211384Composite.Pell

#print axioms A211384Composite.Pell.small_ninth
