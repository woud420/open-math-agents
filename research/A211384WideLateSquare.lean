import A211384WideLateCharge

/-!
# Pressure on late divisors at logarithmic exponents

Suppose W≤X^D, X=a(p), A=a(p²) and A=X^e.
When e≥4(log p+2D+4), more than half the total logarithmic
height of the final p terms has to be supplied by simple prime factors
not inherited from any divisor at most p. The terms' contributions
are counted separately.
-/

namespace A211384Wide
open A211384ABC A211384Research Finset Filter
open OAI.NumberTheory.ABC OAI.NumberTheory.ABC.Effective
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1
open A211384LowMass (round before)
set_option maxHeartbeats 2000000

theorem late_square :
    ∀ᶠ p : ℕ in atTop, ∀ e D : ℕ, 4*(Real.log p+2*D+4)≤e →
      a (p^2)=a p^e → window p≤a p^D →
        a (p^2)^p < lateTotal (p*(p-1)) p ^ 2 := by
  filter_upwards [eventually_ge_atTop 5,A211384Wide.L_atTop.eventually
    (eventually_ge_atTop (heightThreshold (1/1000):ℝ))]
    with p hp ht e D he ha hw
  let b := p*(p-1)
  have hb : 0<b := Nat.mul_pos (by omega) (by omega)
  have h₀ : b+p=p^2 := by
    unfold b
    rw [←Nat.mul_succ,Nat.succ_eq_add_one,Nat.sub_add_cancel (by omega),sq]
  have h₁ : 1<a p := lt_of_lt_of_le (by omega : 1<p) (increasing.id_le _)
  have h₂ := lpos h₁
  have h₃ := Real.log_nonneg (show 1≤(p:ℝ) by exact_mod_cast (show 1≤p by omega))
  have h₄ : (D:ℝ)≥0 := by positivity
  have h₅ : (e:ℝ)≥1 := by linarith
  have h₆ : ((e:ℝ)-D)*L (a p) ≥ L (a p) := le_mul_of_one_le_left h₂.le (by linarith)
  change (heightThreshold (1/1000):ℝ)≤L (a p) at ht
  have h₇ : (heightThreshold (1/1000):ℝ) ≤ L (a (p^2))-L (a p^D) := by
    rw [ha,lpow,lpow]
    rw [sub_mul] at h₆
    exact ht.trans h₆
  have h₈ (n : ℕ) (hn : n∈Ico b (b+p)) : a n<a (p^2) ∧ a (p^2)≤a n+a p^D := by
    obtain ⟨hn₀,hn₁⟩ := mem_Ico.mp hn
    have h₉ := increasing.monotone hn₀
    change a (p^2)-a b≤a p^D at hw
    exact ⟨increasing (by omega),by omega⟩
  have h₉ := late_charge (by norm_num : (0:ℝ)<1/1000) (by norm_num) hb (by omega) h₇ h₈
  have h₁₀ := rad_le (show 0<a p by omega)
  have he₀ : 1≤e := by exact_mod_cast h₅
  rw [ha,rad_pow _ he₀,lpow,lpow] at h₉
  have h₁₁ : e*L (a p) <
      2*((1-2*(1/1000:ℝ))*(e*L (a p))-2*L (radical (a p))-2*(D*L (a p))-
        (2+Real.log p)*L (a p)) := by
    linarith only [mul_le_mul_of_nonneg_right he h₂.le,
      mul_pos (show (0:ℝ)<e by linarith) h₂,h₂,h₁₀]
  have h₁₂ := mul_lt_mul_of_pos_left h₁₁ (by positivity : 0<(p:ℝ))
  rw [ha]
  by_contra! h
  have h₁₃ := lmono (pow_pos (show 0<lateTotal b p from prod_pos fun _ _ => late_pos ..) _) h
  rw [lpow,lpow,lpow] at h₁₃
  norm_num at h₁₃
  linarith only [h₉,h₁₂,h₁₃]

#print axioms late_square
end A211384Wide
