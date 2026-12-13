import A211384WidePrimeFar

/-!
# A radical condition independent of power endpoints

Write A=a(p²), X=a(p) and W=A−a(p(p−1)).
The condition rad(A)^1000 X^500 W^1000≤A^123 ensures a large
simple-prime contribution at each target. It does not require A to be a power.
One case is A=X^e with W≤X and e≥21.
-/

namespace A211384Wide
open A211384ABC Filter Finset A211384Research
open OAI.NumberTheory.ABC OAI.NumberTheory.ABC.Effective
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1
open A211384LowMass (round before)
set_option maxHeartbeats 2000000
set_option exponentiation.threshold 4000

def concentrated (p : ℕ) : Prop :=
  radical (a (p^2))^1000*a p^500*window p^1000 ≤ a (p^2)^123

theorem concentration_power {p e : ℕ} (hp : 0<p)
    (he : 21≤e) (ha : a (p^2)=a p^e) (hw : window p≤a p) : concentrated p := by
  have h₀ := pos p hp
  unfold concentrated
  rw [ha,←pow_mul]
  have h₂ : radical (a p^e)≤a p := by
    change ∏ r∈(a p^e).primeFactors, r ≤ a p
    rw [Nat.primeFactors_pow _ (by omega)]
    exact Nat.le_of_dvd h₀ (Nat.prod_primeFactors_dvd _)
  apply (Nat.mul_le_mul (Nat.mul_le_mul_right (a p^500) (Nat.pow_le_pow_left h₂ 1000))
    (Nat.pow_le_pow_left hw 1000)).trans
  rw [←pow_add,←pow_add]
  exact Nat.pow_le_pow_right h₀ (by omega)

theorem concentrated_size {p : ℕ} (hp : 3≤p) (hc : concentrated p) :
    (a p)^2 * (window p)^2 ≤ a (p^2) ∧
    1000*L (radical (a (p^2)))+500*L (a p)+1000*L (window p)≤123*L (a (p^2)) := by
  have h₀ := pos p (by omega)
  have h₁ := pos (p^2) (by positivity)
  have h₂ : 0<window p := Nat.sub_pos_of_lt (increasing
    (show p*(p-1)<p^2 by rw [sq];exact Nat.mul_lt_mul_of_pos_left (by omega) (by omega)))
  have h₃ := rad_pos h₁
  have h₄ := lmono (by positivity) (show
      radical (a (p^2))^1000*a p^500*window p^1000 ≤ a (p^2)^123 from hc)
  rw [lmul (by positivity) (by positivity),lmul (by positivity) (by positivity),
    lpow,lpow,lpow,lpow] at h₄
  norm_num at h₄
  refine ⟨?_,h₄⟩
  unfold L at *
  suffices h : ((a p:ℝ)^2 * (window p:ℝ)^2 ≤ (a (p^2):ℝ)) from by exact_mod_cast h
  apply (Real.log_le_log_iff (by positivity) (by positivity)).mp
  rw [Real.log_mul (by positivity) (by positivity),Real.log_pow,Real.log_pow]
  norm_num
  linarith only [h₄,Real.log_nonneg (show (1:ℝ)≤a p by exact_mod_cast h₀),
    Real.log_nonneg (show (1:ℝ)≤window p by exact_mod_cast h₂),
    Real.log_nonneg (show (1:ℝ)≤radical (a (p^2)) by exact_mod_cast h₃)]

theorem concentrated_retained :
    ∀ᶠ p : ℕ in atTop, concentrated p →
      window p^2≤a (p^2) ∧
      ∀ q t : ℕ, p<q → q.Prime → 0<t →
        p*(p-1)≤q*t → q*t<p^2 → a (p^2)^3<lateCharge (q*t) p ^ 4 := by
  filter_upwards [eventually_ge_atTop 5,
    A211384Wide.L_atTop.eventually (eventually_ge_atTop (heightThreshold (1/1000):ℝ))]
    with p hp ht hc
  obtain ⟨h₀,h₁⟩ := concentrated_size (by omega) hc
  have hx : 1<a p := lt_of_lt_of_le (by omega : 1<p) (increasing.id_le _)
  have h₂ : 0<window p := Nat.sub_pos_of_lt (increasing
    (show p*(p-1)<p^2 by rw [sq];exact Nat.mul_lt_mul_of_pos_left (by omega) (by omega)))
  have h₃ := lmono (by positivity : 0<(a p)^2*window p^2) h₀
  rw [lmul (by positivity) (by positivity),lpow,lpow] at h₃
  norm_num at h₃
  have h₄ : 0≤L (window p) := Real.log_nonneg (by exact_mod_cast h₂)
  have h₅ := lpos hx
  change (heightThreshold (1/1000):ℝ)≤L (a p) at ht
  have h₆ : (heightThreshold (1/1000):ℝ) ≤ L (a (p^2))-L (window p) := by linarith
  refine ⟨(Nat.le_mul_of_pos_left _ (by positivity)).trans h₀,?_⟩
  intro q t hq₀ hq' ht₀ hl hu
  have ht' : t<p := Nat.lt_of_mul_lt_mul_left
    (show p*t<p*p by rw [←sq];exact (Nat.mul_lt_mul_of_pos_right hq₀ ht₀).trans hu)
  have h₇ := increasing.monotone hl
  have h₈ := prime_log (by norm_num : (0:ℝ)<1/1000) (by norm_num) h₆ hq₀ hq' ht₀
    (increasing hu) (by unfold window;omega)
  by_contra! h
  have h₉ := lmono (pow_pos (late_pos ..) _) h
  rw [lpow,lpow] at h₉
  norm_num at h₉
  linarith only [h₁,h₃,h₄,h₅,h₈,h₉,lmono (pos _ ht₀) (increasing ht').le]

#print axioms concentration_power
#print axioms concentrated_retained
end A211384Wide
