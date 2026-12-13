import A211384WidePrimeCrossings

/-!
# Three quarters of the log height from late divisors

At a power endpoint with exponent e≥9D+13 and width ≤a(p)^D,
the late-charge bound improves to three quarters. This leaves
a quarter even after removing a divisor of square-root size.
-/

namespace A211384Wide
open A211384ABC Filter Finset A211384Research
open OAI.NumberTheory.ABC OAI.NumberTheory.ABC.Effective
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1
open A211384LowMass (round before)
set_option maxHeartbeats 2000000

theorem retained :
    ∀ᶠ p : ℕ in atTop, ∀ e D : ℕ, 9*D+13≤e →
      a (p^2)=a p^e → window p≤a p^D →
        ∀ q t : ℕ, p<q → q.Prime → 0<t →
          p*(p-1)≤q*t → q*t<p^2 → a (p^2)^3<lateCharge (q*t) p ^ 4 := by
  filter_upwards [eventually_ge_atTop 5,
    A211384Wide.L_atTop.eventually (eventually_ge_atTop (heightThreshold (1/1000):ℝ))]
    with p hp ht e D he ha hw q t hq₀ hq' ht₀ hl hu
  have ht' : t<p := Nat.lt_of_mul_lt_mul_left
    (show p*t<p*p by rw [←sq];exact (Nat.mul_lt_mul_of_pos_right hq₀ ht₀).trans hu)
  have hx : 1<a p := lt_of_lt_of_le (by omega : 1<p) (increasing.id_le _)
  have h₀ := lpos hx
  have h₁ : (9:ℝ)*D+13≤e := by exact_mod_cast he
  change (heightThreshold (1/1000):ℝ)≤L (a p) at ht
  have h₂ : (heightThreshold (1/1000):ℝ) ≤ L (a (p^2))-L (a p^D) := by
    rw [ha,lpow,lpow,←sub_mul]
    exact ht.trans (le_mul_of_one_le_left h₀.le (by linarith [Nat.cast_nonneg (α:=ℝ) D]))
  have h₃ := increasing.monotone hl
  unfold window at hw
  have h₄ := prime_log (by norm_num : (0:ℝ)<1/1000) (by norm_num) h₂ hq₀ hq' ht₀
    (increasing hu) (by omega)
  rw [ha,rad_pow _ (by omega),lpow,lpow] at h₄
  by_contra! h
  have h₅ := lmono (pow_pos (late_pos ..) _) h
  rw [ha,lpow,lpow,lpow] at h₅
  norm_num at h₅
  have h₆ : (0:ℝ)≤D := by positivity
  linarith only [h₄,h₅,h₀,lmono (pos _ ht₀) (increasing ht').le,rad_le (show 0<a p by omega),
    mul_le_mul_of_nonneg_right h₁ h₀.le,mul_nonneg h₆ h₀.le]

#print axioms retained
end A211384Wide
