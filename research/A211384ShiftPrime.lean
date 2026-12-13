import A211384ShiftPrefix

/-!
# Prime powers on growing bands

The error in removing higher prime powers is at most C √(ckp)/p.
Adapted from A211384BoxPrimeError for all prefixes with x⁷ in place of k³.
-/

noncomputable section
namespace A211384Shift
set_option exponentiation.threshold 500

open Finset Filter Topology ArithmeticFunction A211384Box A211384Vaughan

private theorem error_upper {b c : ℝ} (hc : b < c) (p : ℕ) (h : ℤ) :
    ‖wave b c h p Λ - ∑ t ∈ primes b c p, (weight p t : ℂ)*E (h*phase p t)‖ ≤
      (Chebyshev.psi (c*p) - Chebyshev.theta (c*p))/p := by
  apply (error hc h p).trans
  have hle := Nat.primesLE_mono (Nat.floor_mono
    (mul_le_mul_of_nonneg_right hc.le (Nat.cast_nonneg (α := ℝ) p)))
  have hs : ∑ t ∈ primes b c p, weight p t =
      (Chebyshev.theta (c*p) - Chebyshev.theta (b*p))/p := by
    rw [Chebyshev.theta_eq_sum_primesLE, Chebyshev.theta_eq_sum_primesLE,
      ← sum_sdiff hle, add_sub_cancel_right, sum_div]
    rfl
  rw [hs, ← sub_div]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg p)
  linarith [Chebyshev.theta_le_psi (b*p)]

private theorem root_error {x p c : ℝ} (hx : 0 < x) (hp : x^18 ≤ p) (hc : c ≤ x) :
    x^8 * Real.sqrt (c*x*p) ≤ p := by
  have hp' : 0 < p := (pow_pos hx 18).trans_le hp
  rw [mul_comm, ← le_div_iff₀ (by positivity), Real.sqrt_le_iff]
  refine ⟨by positivity, ?_⟩
  apply le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hc hx.le) hp'.le)
  rw [div_pow, le_div_iff₀ (by positivity)]
  calc
    _ = x^18*p := by ring
    _ ≤ p*p := mul_le_mul_of_nonneg_right hp hp'.le
    _ = _ := (sq p).symm

theorem error_small {b c ε : ℝ} (hb : 0 < b) (hc : b < c) (hε : 0 < ε) :
    ∀ᶠ p : ℕ in atTop, ∀ d : ℝ, b < d → d ≤ c → ∀ h : ℤ,
      (x p:ℝ)^7 * ‖wave (b*x p) (d*x p) h p Λ -
        ∑ t ∈ primes (b*x p) (d*x p) p, (weight p t : ℂ)*E (h*phase p t)‖ ≤ ε := by
  obtain ⟨C,hC⟩ := Chebyshev.psi_sub_theta_le_mul_sqrt
  have ht : Tendsto (fun p : ℕ => (x p:ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp x_atTop
  filter_upwards [x_pos,ht.eventually (eventually_ge_atTop c),
    ht.eventually (eventually_ge_atTop (|C|/ε))] with p hk hkc he
  intro d hd hd₁ h
  have hk' : (0:ℝ) < x p := (hb.trans hc).trans_le hkc
  have hp : (x p:ℝ)^18 ≤ p := by
    have h₁ : x p ^ 18 ≤ k p ^ 9 := by
      rw [show 18=2*9 by decide,pow_mul]
      exact Nat.pow_le_pow_left (x_le p) 9
    exact_mod_cast h₁.trans ((Nat.pow_le_pow_right (hk.trans_le ((Nat.le_self_pow (by decide : 2 ≠ 0) _).trans (x_le p))) (by decide : 9 ≤ 400)).trans (k_pow_le p))
  have hp' : (0:ℝ) < p := (pow_pos hk' 18).trans_le hp
  have hbound := (hC (d*x p*p)).trans
    (mul_le_mul_of_nonneg_right (le_abs_self C) (Real.sqrt_nonneg _))
  apply le_trans (mul_le_mul_of_nonneg_left
    ((error_upper (mul_lt_mul_of_pos_right hd hk') p h).trans
      (div_le_div_of_nonneg_right hbound hp'.le)) (by positivity))
  have hC' : |C| ≤ x p * ε := (div_le_iff₀ hε).mp he
  rw [← mul_div_assoc, div_le_iff₀ hp']
  calc
    _ ≤ (x p:ℝ)^7 * (x p * ε * Real.sqrt (d*x p*p)) := by gcongr
    _ = ε * ((x p:ℝ)^8 * Real.sqrt (d*x p*p)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (root_error hk' hp (hd₁.trans hkc)) hε.le

theorem prime_prefix {b c ε : ℝ} {A : ℕ} (hb : 0 < b) (hc : b < c) (hε : 0 < ε) :
    ∀ᶠ p : ℕ in atTop, ∀ d : ℝ, b < d → d ≤ c → ∀ h : ℤ,
      h ≠ 0 → |h| ≤ (A:ℤ)*(x p:ℤ)^4 →
      (x p:ℝ)^7 * ‖primeSum (b*x p) (d*x p) p h‖ ≤ ε := by
  have h₀ : 0 < ε/2 := by positivity
  filter_upwards [wave_prefix (A:=A) hb hc h₀,error_small hb hc h₀]
    with p hw he d hd hd' h hh hf
  have h₁ := hw d hd hd' h hh hf
  have h₂ := he d hd hd' h
  rw [norm_sub_rev] at h₂
  unfold primeSum
  apply le_trans (mul_le_mul_of_nonneg_left
    (norm_le_norm_sub_add _ (wave (b*x p) (d*x p) h p Λ)) (by positivity))
  rw [mul_add]
  linarith only [h₁,h₂]

end A211384Shift
