import A211384ScaleReciprocal

/-!
# A superpolynomial gap for quotients in either orientation

For k>l, 0<p≤q, write d=k−l, U=a(kp)/a(p), V=a(lq)/a(q).
If a(lq)≤a(kp)+B a(p), then U+B−V exceeds every fixed power of d
for sufficiently large d, uniformly in the other variables. The
unit step application has B=0 or B=1 according to orientation.
-/

namespace A211384Scale
open Filter OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy
set_option maxHeartbeats 2000000

theorem gap_bound {F d : ℕ} (hd : 4≤d)
    (hg : ∀ b n : ℕ, 0<b → d*b≤n → 2*F*a b<a n)
    (hf : ∀ b n : ℕ, 0<b → d*b≤6*n → F*a b<a n)
    (k l p q B : ℕ) (he : d=k-l) (hp : 0<p) (hpq : p≤q)
    (hb : a (l*q)≤a (k*p)+B*a p) : mult l q+F < mult k p+B := by
  have hd' : 0<d := by omega
  have h₀ := mult_eq l q
  have h₁ := mult_eq k p
  have h₂ := Nat.mul_le_mul_left (mult l q) (increasing.monotone hpq)
  have h₃ := pos _ hp
  apply Nat.lt_of_mul_lt_mul_right (a:=a p)
  rw [add_mul,add_mul,←h₁]
  by_cases hl : 2*p≤q
  · have h₄ : 2*a p≤a q := by
      apply le_trans _ (increasing.monotone hl)
      rw [mult_eq]
      exact Nat.mul_le_mul_right _ (mult_lower hp 2)
    have h₅ := Nat.mul_le_mul_left (mult l q) h₄
    rw [mul_left_comm] at h₅
    have h₆ := hg p (k*p) hp (by exact Nat.mul_le_mul_right _ (by omega))
    rw [mul_assoc] at h₆
    omega
  by_cases hs : d*p≤2*l*(q-p)
  · have h₄ : p<q := by
      by_contra! h
      rw [Nat.sub_eq_zero_of_le h,mul_zero] at hs
      exact (Nat.mul_pos hd' hp).not_ge hs
    have h₅ := reciprocal_bound hf p q l hp h₄ (by omega) hs
    rw [Nat.mul_sub,←h₀] at h₅
    omega
  have h₄ : d*p≤2*(k*p-l*q) := by
    have h₅ : d*p=k*p-l*p := by rw [he,Nat.sub_mul]
    have h₆ := Nat.mul_le_mul_right p (show l≤k by omega)
    rw [mul_assoc,Nat.mul_sub] at hs
    omega
  have h₅ := interval_bound (by decide : 0<2) hd hf _ _ _ hp h₄
  omega

theorem uniform_gap (A r : ℕ) :
    ∀ᶠ d : ℕ in atTop, ∀ k l p q B : ℕ, d=k-l → 0<p → p≤q →
      a (l*q)≤a (k*p)+B*a p →
      mult l q+A*d^r < mult k p+B := by
  filter_upwards [uniform_growth (2*A) r 1 (by decide),uniform_growth A r 6 (by decide),
    eventually_ge_atTop 4] with d hg hf hd
  apply gap_bound hd _ hf
  simpa only [one_mul,mul_assoc] using hg

theorem adjacent_gap (A r : ℕ) :
    ∀ᶠ d : ℕ in atTop, ∀ k l p q : ℕ, d=k-l → 0<p → p≤q →
      a (l*q)≤a (k*p)+1 →
      mult l q+A*d^r < mult k p := by
  filter_upwards [uniform_gap (A+1) r,eventually_gt_atTop 0] with d hg hd k l p q he hp hpq hb
  have h₀ := hg k l p q 1 he hp hpq (by rw [one_mul];have := pos _ hp;omega)
  rw [add_mul,one_mul] at h₀
  have := pow_pos hd r
  omega

theorem either_orientation (A r : ℕ) :
    ∀ᶠ d : ℕ in atTop, ∀ n k l p q : ℕ, Bad n → d=k-l → 0<p → p≤q →
      ((n=k*p ∧ n-1=l*q) ∨ (n=l*q ∧ n-1=k*p)) →
      mult l q+A*d^r < mult k p := by
  filter_upwards [adjacent_gap A r] with d hg n k l p q hn he hp hpq hb
  apply hg k l p q he hp hpq
  have h₀ := hn.2.2.2.2
  rcases hb with ⟨h₁,h₂⟩|⟨h₁,h₂⟩ <;> rw [←h₁,←h₂] <;> omega

end A211384Scale
#print axioms A211384Scale.uniform_gap
#print axioms A211384Scale.adjacent_gap
#print axioms A211384Scale.either_orientation
