import A211384WidePrimeBarrier

/-!
# A restriction on unbounded square-step multipliers

Write A=a(p²), X=a(p), W=A−a(p(p−1)) and M for the product
of primes dividing A but not X with multiplicity at most eight.
The radical condition holds whenever M^128≤A and X^300 W^212≤A.
This covers W=X and A≥X^512, without assuming a power endpoint
or any restriction on B=a(p²−1).
-/

namespace A211384Wide
open A211384ABC Filter Finset A211384Research
open OAI.NumberTheory.ABC OAI.NumberTheory.ABC.Effective
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1
set_option maxHeartbeats 2000000
set_option exponentiation.threshold 2000

theorem radical_eight {A X : ℕ} (ha : 0<A) (hd : X∣A) :
    9*L (radical A) ≤ L A+8*L X+8*L (mass A X 8) := by
  have hx := Nat.pos_of_dvd_of_pos hd ha
  obtain ⟨T,ht⟩ := hd
  have ht' := Nat.pos_of_mul_pos_left (show 0<X*T by omega)
  have h₀ := mass_estimate (A:=A) (B:=1) (X:=X) (Y:=1) ht' (by simpa)
    (show A*1=X*1*T by simpa using ht) 8
  unfold gain at h₀
  rw [mul_one,mul_one] at h₀
  norm_num at h₀
  have h₁ := rad_mul hx ht'
  rw [←ht] at h₁
  have h₂ := congrArg L ht
  rw [lmul hx ht'] at h₂
  linarith only [h₀,h₁,h₂,rad_le hx]

theorem eight_size {p : ℕ} (hp : 3≤p)
    (hx : (a p)^300*window p^212≤a (p^2))
    (hm : mass (a (p^2)) (a p) 8 ^128≤a (p^2)) : concentrated p := by
  have hp₀ := pos p (by omega)
  have hp₁ := pos (p^2) (by positivity)
  have hw : 0<window p := Nat.sub_pos_of_lt (increasing
    (show p*(p-1)<p^2 by rw [sq];exact Nat.mul_lt_mul_of_pos_left (by omega) (by omega)))
  have h₀ := lmono (by positivity) hx
  rw [lmul (by positivity) (by positivity),lpow,lpow] at h₀
  have h₁ := lmono (pow_pos (mass_pos ..) _) hm
  rw [lpow] at h₁
  norm_num at h₀ h₁
  have h₂ := radical_eight hp₁ (term_dvd (dvd_pow_self _ (by decide : 2≠0)))
  have h₃ := rad_pos hp₁
  have h₄ : 0≤L (a p) := Real.log_nonneg (by exact_mod_cast hp₀)
  have h₅ : 0≤L (window p) := Real.log_nonneg (by exact_mod_cast hw)
  have h₆ : 0≤L (a (p^2)) := Real.log_nonneg (by exact_mod_cast hp₁)
  by_contra h'
  unfold concentrated at h'
  have h₇ : L (a (p^2)^123) <
      L (radical (a (p^2))^1000*a p^500*window p^1000) :=
    Real.log_lt_log (by positivity) (by exact_mod_cast lt_of_not_ge h')
  rw [lmul (by positivity) (by positivity),lmul (by positivity) (by positivity),
    lpow,lpow,lpow,lpow] at h₇
  norm_num at h₇
  linarith only [h₀,h₁,h₂,h₄,h₅,h₆,h₇]

theorem eight_barrier (ε : ℝ) (hε : 0<ε) :
    ∃ J : ℕ, 0<J ∧ ∀ᶠ p : ℕ in atTop,
      ∀ R L : ℕ, 1<R → R^J≤p → 4+2*Real.log p≤ε*L →
        (#(weakIndices p R L):ℝ)+1 < (1/2-ε)*p →
        (a p)^300*window p^212≤a (p^2) →
        a (p^2) < mass (a (p^2)) (a p) 8 ^128 := by
  obtain ⟨J,hJ,h⟩ := barrier ε hε
  refine ⟨J,hJ,?_⟩
  filter_upwards [eventually_ge_atTop 3,h] with p hp h R L hR hR' hL hs hx
  exact lt_of_not_ge (fun hm => h R L hR hR' hL hs (eight_size hp hx hm))

#print axioms eight_barrier
end A211384Wide
