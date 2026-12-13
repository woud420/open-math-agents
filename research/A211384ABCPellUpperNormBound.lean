import A211384ABCPellUpperNormCarry

/-!
# A uniform 2/5 estimate for the tangent chart

When the quadratic is nonzero its divisibility by g³ yields a bound
g³ ≪ h². Otherwise a cubic norm bounds g in terms of the coefficients.
-/

namespace A211384ABC.UpperSlope

set_option maxHeartbeats 2400000

theorem chart_bound {N a b M g h q x p : ℤ}
    (hn : 100≤N) (hg : 0<g) (hh : 0<h) (hp : 0<p) (hp' : p≤N)
    (ha : 0≤a) (ha' : a≤N) (hb : |b|≤N) (hm : 0≤M) (hm' : M≤N)
    (hz : |M-a^3|≤N) (hx : 0≤x) (hx' : x≤N*h)
    (hw : x-a*h=q*g) (he : g*(M*h^3-x^3)=3*p*(b*h^2+p*q-2*a*h*(x-a*h)-(x-a*h)^2))
    (hne : tangentNorm a b (M-a^3) M≠0) :
    g^3≤N^192*h^2 := by
  let z := M-a^3
  let w := x-a*h
  have hn₀ : 0<N := by omega
  have hn₁ : 1≤N := by omega
  have ha₀ : |a|≤N := by rwa [abs_of_nonneg ha]
  have hp₀ : |p|≤N := by rwa [abs_of_pos hp]
  have hw₀ : |w|≤N*h := by
    have h₀ := mul_le_mul_of_nonneg_right ha' hh.le
    have h₁ := mul_nonneg ha hh.le
    unfold w
    rw [abs_le]
    omega
  have hq : |q| * g≤N*h := by rw [←abs_of_pos hg,←abs_mul,←hw];exact hw₀
  have hq₀ : |q|≤N*h := (le_mul_of_one_le_right (abs_nonneg _) hg).trans hq
  by_cases hzq : Q a b z p h w q≠0
  · have h₀ : g^3∣3*p^3*Q a b z p h w q := by
      apply tangent_carry hw
      unfold z
      linear_combination he
    have h₁ := abs_pos.mpr (mul_ne_zero (show 3*p^3≠0 by positivity) hzq)
    have h₂ := Int.le_of_dvd h₁ (show g^3 ∣ |3*p^3*Q a b z p h w q| by
      rcases le_total 0 (3*p^3*Q a b z p h w q) with hi|hi
      · rw [abs_of_nonneg hi]
        exact h₀
      rw [abs_of_nonpos hi]
      exact dvd_neg.mpr h₀)
    exact h₂.trans ((bounded_Q hn hh hg ha₀ hb hz hp₀ hw₀ hq).trans
      (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hn₁ (by decide)) (sq_nonneg _)))
  push Not at hzq
  have h₁ : g*|M*h^3-x^3|≤N^8*h^3 := by
    rw [←abs_of_pos hg,←abs_mul,he,abs_mul,abs_of_pos (show 0<3*p by positivity)]
    change 3*p*|b*h^2+p*q-2*a*h*w-w^2|≤_
    have h₂ : |b*h^2+p*q-2*a*h*w-w^2|≤5*N^2*h^2 := by
      apply (abs_sub ..).trans
      refine le_trans (add_le_add_left (abs_sub _ _) _) ?_
      refine le_trans (add_le_add_left (add_le_add_left (abs_add_le _ _) _) _) ?_
      simp only [abs_mul,abs_pow,abs_of_pos hh,abs_of_pos hp,abs_of_pos (by decide : 0<(2:ℤ))]
      have h₃ := le_self_pow₀ hn₁ (by decide : 2≠0)
      have h₄ := le_self_pow₀ (by omega : 1≤h) (by decide : 2≠0)
      calc
        _ ≤ N^2*h^2+N*(N*h)+2*N*h*(N*h)+(N*h)^2 := by
          have := hb.trans h₃
          gcongr
        _ ≤ _ := by nlinarith only [mul_le_mul_of_nonneg_left h₄ (sq_nonneg N)]
    calc
      _ ≤ 3*N*(5*N^2*h^2) := by gcongr
      _ = 15*N^3*h^2 := by ring
      _ ≤ N^5*N^3*h^3 := by
        have h₃ : 15≤N^5 := by linarith only [hn,le_self_pow₀ hn₁ (by decide : 5≠0)]
        gcongr;omega
      _ = _ := by ring
  have h₂ : g*|((qa b-qb a b z*a+qc a b z*a^2)*h^2+
      (qb a b z-2*qc a b z*a)*h*x+qc a b z*x^2)|≤N^8*h^2 := by
    rw [show (qa b-qb a b z*a+qc a b z*a^2)*h^2+
      (qb a b z-2*qc a b z*a)*h*x+qc a b z*x^2 = -(9*p*b^3*q) by
        unfold Q w at hzq
        linear_combination hzq]
    rw [abs_neg,abs_mul,abs_mul,abs_mul,abs_pow,abs_of_pos hp,
      abs_of_pos (by decide : 0<(9:ℤ)),mul_left_comm g,mul_comm g]
    calc
      _ ≤ 9*N*N^3*(N*h) := by gcongr
      _ = 9*N^5*h := by ring
      _ ≤ N^3*N^5*h^2 := by
        have h₃ : 9≤N^3 := by linarith only [hn,le_self_pow₀ hn₁ (by decide : 3≠0)]
        have h₄ := le_self_pow₀ (by omega : 1≤h) (by decide : 2≠0)
        gcongr
      _ = _ := by ring
  obtain ⟨haq,hbq,hcq⟩ := coefficient_bound hn ha₀ hb hz
  have h₃ : |qa b-qb a b z*a+qc a b z*a^2| ≤ N^8 := by
    apply (abs_add_le ..).trans
    refine le_trans (add_le_add_left (abs_sub _ _) _) ?_
    rw [abs_mul,abs_mul,abs_pow]
    calc
      _ ≤ 9*N^4+21*N^4*N+25*N^4*N^2 := by gcongr
      _ = 9*N^4+21*N^5+25*N^6 := by ring
      _ ≤ 9*N^6+21*N^6+25*N^6 := by gcongr <;> omega
      _ = 55*N^6 := by ring
      _ ≤ N^2*N^6 := by gcongr;nlinarith
      _ = _ := by ring
  have h₄ : |qb a b z-2*qc a b z*a| ≤ N^8 := by
    apply (abs_sub ..).trans
    rw [abs_mul,abs_mul,abs_of_pos (by decide : 0<(2:ℤ))]
    calc
      _ ≤ 21*N^4+2*(25*N^4)*N := by gcongr
      _ = 21*N^4+50*N^5 := by ring
      _ ≤ 21*N^6+50*N^6 := by gcongr <;> omega
      _ = 71*N^6 := by ring
      _ ≤ N^2*N^6 := by gcongr;nlinarith
      _ = _ := by ring
  have h₅ : |qc a b z| ≤ N^8 := by
    apply hcq.trans
    rw [show N^8=N^4*N^4 by ring]
    have := le_self_pow₀ hn₁ (by decide : 4≠0)
    gcongr
    omega
  have h₆ := le_self_pow₀ hn₁ (by decide : 8≠0)
  have h₇ := norm_limit (hn.trans h₆) hh hx
    (hx'.trans (mul_le_mul_of_nonneg_right h₆ hh.le)) hg h₃ h₄ h₅ hm (hm'.trans h₆) h₁ h₂ hne
  calc
    g^3 ≤ ((N^8)^8)^3 := by gcongr
    _ = N^192 := by rw [←pow_mul,←pow_mul]
    _ ≤ _ := le_mul_of_one_le_right (by positivity) (one_le_pow₀ (by omega))

end A211384ABC.UpperSlope

#print axioms A211384ABC.UpperSlope.chart_bound
