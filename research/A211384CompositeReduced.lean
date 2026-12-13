import A211384CompositeDescent

/-!
# Bounds after the mixed cofactor descent

For k small compared with Y, tY≤6k² and mY≤kt.
A nonzero remainder then implies Y³ ≪ k⁴.
-/

namespace A211384Composite.Pell
set_option maxHeartbeats 3000000

variable {Y k c t m : ℤ}

private theorem first_bound (hY : 100000000≤Y) (hc : 1≤c) (hc' : c≤3)
    (hk : 1≤k) (hk' : 10000000*k≤Y) (h₁ : first Y k c t) :
    4≤k ∧ 1≤t ∧ t*Y≤6*k^2 := by
  unfold first at h₁
  have h₂ : 16*Y*Y≤16*Y^2+8*Y+1-k := by nlinarith only [hk',hk]
  have h₃ : 0<16*Y^2+8*Y+1-k := lt_of_lt_of_le (by positivity) h₂
  have h₄ : 4≤k := by
    by_contra! h
    have h₅ := mul_le_mul (show k≤3 by omega) (show k≤3 by omega)
      (by omega) (by decide : (0:ℤ)≤3)
    have h₆ : -150*Y ≤ 4*c*(k^2+5*k-12)*Y+c*(k-1)*(7*k-4) := by
      have hl := mul_le_mul_of_nonneg_left (by nlinarith : -12≤k^2+5*k-12)
        (by omega : 0≤4*c)
      have hn : 0≤c*(k-1)*(7*k-4) := by
        exact mul_nonneg (mul_nonneg (by omega) (by omega)) (by omega)
      nlinarith only [hn,mul_le_mul_of_nonneg_right
        (by omega : -150≤4*c*(k^2+5*k-12)) (by omega : 0≤Y)]
    have h₇ : 4*c*(k^2+5*k-12)*Y+c*(k-1)*(7*k-4) ≤ 300*Y := by
      have hu := mul_le_mul_of_nonneg_left (by nlinarith only [h,h₅] : k^2+5*k-12≤12)
        (by omega : 0≤4*c)
      have ht := mul_le_mul (mul_le_mul hc' (show k-1≤2 by omega) (by omega) (by decide))
        (show 7*k-4≤17 by omega) (by omega) (by decide)
      nlinarith only [ht,hY,mul_le_mul_of_nonneg_right
        (by omega : 4*c*(k^2+5*k-12)≤144) (by omega : 0≤Y)]
    have ht : t=0 := by
      rcases lt_trichotomy t 0 with h|h|h
      · have := mul_le_mul_of_nonneg_right (by omega : t≤ -1) h₃.le
        nlinarith only [this,h₁,h₂,h₆,hY]
      · exact h
      have := mul_le_mul_of_nonneg_right (by omega : 1≤t) h₃.le
      nlinarith only [this,h₁,h₂,h₇,hY]
    rw [ht,zero_mul] at h₁
    interval_cases k <;> norm_num at h₁ <;> first | omega | nlinarith
  have hC : 0<c := by omega
  have hk₀ : 0<k := by omega
  have h₅ : 0<4*c*(k^2+5*k-12)*Y+c*(k-1)*(7*k-4) := by
    have : 0<k^2+5*k-12 := by nlinarith
    have : 0<k-1 := by omega
    have : 0<7*k-4 := by omega
    positivity
  have ht : 0 < t := pos_of_mul_pos_left (by rw [h₁];exact h₅) h₃.le
  refine ⟨h₄,by omega,?_⟩
  have h₆ := mul_le_mul_of_nonneg_left h₂ ht.le
  have h₇ := mul_le_mul (show 4*c≤12 by omega)
    (show k^2+5*k-12≤4*k^2 by nlinarith only [h₄]) (by nlinarith) (by decide)
  have h₈ : c*(k-1)*(7*k-4) ≤ 3*k*(7*k) :=
    mul_le_mul (mul_le_mul hc' (by omega) (by omega) (by decide)) (by omega)
      (by omega) (by positivity)
  apply le_of_mul_le_mul_right _ (show 0<16*Y by positivity)
  nlinarith only [h₆,h₁,h₈,mul_le_mul_of_nonneg_right h₇
    (by omega : 0≤Y),mul_le_mul_of_nonneg_left hY (sq_nonneg k)]


private theorem second_bound (hY : 100000000≤Y) (hc : 1≤c) (hc' : c≤3)
    (hk : 4≤k) (hk' : 10000000*k≤Y) (ht : 1≤t) (ht' : t*Y≤6*k^2)
    (h₂ : second Y k c t m) :
    1 ≤ m ∧ m*Y≤k*t := by
  unfold second at h₂
  have hk₀ : 0<k := by omega
  have h₀ : 0<Y := by omega
  have h₁ : t≤k := by
    apply le_of_mul_le_mul_right _ h₀
    nlinarith only [ht',mul_le_mul_of_nonneg_right hk' hk₀.le]
  have h₃ := mul_le_mul_of_nonneg_right hc' hk₀.le
  have h₄ := mul_le_mul_of_nonneg_left hk (by omega : 0≤c)
  have h₆ : 1000<k := by
    by_contra! h
    have h₇ := mul_le_mul h h hk₀.le (by decide : (0:ℤ)≤1000)
    nlinarith only [h₇,ht',mul_le_mul_of_nonneg_right ht h₀.le,hY]
  have hm₀ : 0 ≤ m := by
    by_contra! h
    have hm₁ := mul_le_mul_of_nonneg_right (by omega : m≤ -1)
      (show 0≤4*Y+7 by omega)
    have h₇ := mul_le_mul_of_nonneg_left ht hk₀.le
    nlinarith only [h₂,h₁,hm₁,h₇,h₃,hk',hc,hk]
  have hm : 1 ≤ m := by
    by_contra! h
    rw [show m=0 by omega,zero_mul] at h₂
    have hx : (k-36)*(t-46*c)=1568*c := by
      nlinarith only [h₂]
    have hk₃ : 0<k-36 := by omega
    have h₇ : 0 < t-46*c := pos_of_mul_pos_right
      (by rw [hx];omega : 0<(k-36)*(t-46*c)) hk₃.le
    have hf := mul_le_mul_of_nonneg_left (show 1≤t-46*c by omega) hk₃.le
    have h₈ : k≤5000 := by omega
    have h₉ := mul_le_mul h₈ h₈ hk₀.le (by decide : (0:ℤ)≤5000)
    nlinarith only [ht',h₉,mul_le_mul_of_nonneg_right (show 47≤t by omega) h₀.le,hY]
  refine ⟨hm,?_⟩
  nlinarith only [h₂,hm,h₄,ht,hc]

theorem small_k (hY : 100000000≤Y) (hc : 1≤c) (hc' : c≤3)
    (hk : 1≤k) (hk' : 10000000*k≤Y) (h₁ : first Y k c t)
    (h₂ : second Y k c t m) (h₃ : third Y k c t m) :
    Y^3 ≤ 30000000*k^4 := by
  obtain ⟨hk₄,ht,ht'⟩ := first_bound hY hc hc' hk hk' h₁
  obtain ⟨hm,hm'⟩ := second_bound hY hc hc' hk₄ hk' ht ht' h₂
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
  have h₆ := Int.le_of_dvd (show 0<7*m^2+336*m*t+40992*m*c+175616*c*t by positivity)
    (resultant h₂ h₃)
  have h₇ : k≤700000*(m*t) := by
    have hL := mul_le_mul_of_nonneg_left h₄ hm₀.le
    have hM := mul_le_mul_of_nonneg_left hc' hm₀.le
    have hN := mul_le_mul_of_nonneg_right hc' ht₀.le
    nlinarith only [h₆,hL,hM,hN,mul_le_mul_of_nonneg_left ht hm₀.le,
      mul_le_mul_of_nonneg_right hm ht₀.le,hm]
  have h₈ : k*Y ≤ 700000*k*t^2 := by
    nlinarith only [mul_le_mul_of_nonneg_right h₇ h₀.le,
      mul_le_mul_of_nonneg_right hm' ht₀.le]
  have h₉ := le_of_mul_le_mul_left (show k*Y ≤ k*(700000*t^2) by
    nlinarith only [h₈]) hk₀
  nlinarith only [mul_le_mul_of_nonneg_right h₉ (sq_nonneg Y),
    mul_le_mul ht' ht' (by positivity) (by positivity),sq_nonneg (k^2)]

end A211384Composite.Pell

#print axioms A211384Composite.Pell.small_k
