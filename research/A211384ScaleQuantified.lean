import A211384ScaleGlobalGap
import A211384ScaleDilate

/-!
# A quantitative bound on the difference of two quotients

Let L=⌊log₂(k−l)⌋. In either orientation of a unit step, for
sufficiently large k−l the difference a(kp)/a(p)−a(lq)/a(q)
has 2359296th power greater than L^L, uniformly over 0<p≤q.
-/

namespace A211384Scale
open Filter OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy
set_option maxHeartbeats 2100000
set_option exponentiation.threshold 3000000

theorem quantitative :
    ∀ᶠ d : ℕ in atTop, ∀ F b n : ℕ, F^2359296≤lowerCost d → 0<b → d*b≤6*n →
      4*F*a b < a n := by
  filter_upwards [dilation 42,eventually_ge_atTop 24] with d hg hd F b n hF hb hn
  have h₀ := Nat.le_mul_of_pos_right d hb
  have h₁ : 0<n/4 := by omega
  have h₂ := hg b (n/4) hb (by omega)
  have h₃ := (Nat.mul_le_mul_right _ hF).trans_lt h₂
  rw [←mul_pow] at h₃
  have h₄ := (Nat.pow_lt_pow_iff_left (by decide : 2359296≠0)).mp h₃
  have h₅ := Nat.mul_le_mul_right (a (n/4)) (mult_lower h₁ 4)
  rw [←mult_eq] at h₅
  rw [mul_assoc]
  exact (Nat.mul_lt_mul_of_pos_left h₄ (by decide : 0<4)).trans_le
    (h₅.trans (increasing.monotone (by omega)))

theorem quantitative_gap :
    ∀ᶠ d : ℕ in atTop, ∀ k l p q : ℕ, d=k-l → 0<p → p≤q →
      a (l*q)≤a (k*p)+1 →
      lowerCost d < (mult k p-mult l q)^2359296 := by
  filter_upwards [quantitative,adjacent_gap 0 1,eventually_ge_atTop 24]
    with d hg ha hd k l p q he hp hpq hb
  by_contra! hh
  have h₀ := ha k l p q he hp hpq hb
  let F := mult k p-mult l q
  have h₁ : 0<F := by unfold F;omega
  have h₂ : ∀ b n, 0<b → d*b≤n → 2*(F+1)*a b<a n := by
    intro b n h h'
    exact (Nat.mul_le_mul_right _ (show 2*(F+1)≤4*F by omega)).trans_lt
      (hg F b n hh h (by omega))
  have h₃ : ∀ b n, 0<b → d*b≤6*n → (F+1)*a b<a n := by
    intro b n h h'
    exact (Nat.mul_le_mul_right _ (show F+1≤4*F by omega)).trans_lt (hg F b n hh h h')
  have h₄ := gap_bound (by omega : 4≤d) h₂ h₃ k l p q 1 he hp hpq
    (by rw [one_mul];have := pos p hp;omega)
  unfold F at h₄
  omega

theorem quantitative_either :
    ∀ᶠ d : ℕ in atTop, ∀ n k l p q : ℕ, Bad n → d=k-l → 0<p → p≤q →
      ((n=k*p ∧ n-1=l*q) ∨ (n=l*q ∧ n-1=k*p)) →
      (Nat.log 2 d)^(Nat.log 2 d) < (mult k p-mult l q)^2359296 := by
  filter_upwards [quantitative_gap] with d hg n k l p q hn he hp hpq hb
  apply hg k l p q he hp hpq
  have h₀ := hn.2.2.2.2
  rcases hb with ⟨h₁,h₂⟩|⟨h₁,h₂⟩ <;> rw [←h₁,←h₂] <;> omega

end A211384Scale
#print axioms A211384Scale.quantitative
#print axioms A211384Scale.quantitative_gap
#print axioms A211384Scale.quantitative_either
