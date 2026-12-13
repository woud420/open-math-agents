import A211384BoxUniformHit

/-!
# Prime powers on growing bands

The error in removing higher prime powers is at most C √(ckp)/p.
After multiplication by k³ this is at most C/k when k≥c and p≥k¹⁰.
-/

noncomputable section
namespace A211384Vaughan

open Finset Filter Topology ArithmeticFunction A211384Box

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

private theorem root_error {x p c : ℝ} (hx : 0 < x) (hp : x^10 ≤ p) (hc : c ≤ x) :
    x^4 * Real.sqrt (c*x*p) ≤ p := by
  have hp' : 0 < p := (pow_pos hx 10).trans_le hp
  rw [mul_comm, ← le_div_iff₀ (by positivity), Real.sqrt_le_iff]
  refine ⟨by positivity, ?_⟩
  apply le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hc hx.le) hp'.le)
  rw [div_pow, le_div_iff₀ (by positivity)]
  calc
    _ = x^10*p := by ring
    _ ≤ p*p := mul_le_mul_of_nonneg_right hp hp'.le
    _ = _ := (sq p).symm

theorem error_small {b c ε : ℝ} (hb : 0 < b) (hc : b < c) (hε : 0 < ε) :
    ∀ᶠ p : ℕ in atTop, ∀ h : ℤ,
      (k p:ℝ)^3 * ‖wave (b*k p) (c*k p) h p Λ -
        ∑ t ∈ primes (b*k p) (c*k p) p, (weight p t : ℂ)*E (h*phase p t)‖ ≤ ε := by
  obtain ⟨C,hC⟩ := Chebyshev.psi_sub_theta_le_mul_sqrt
  have ht : Tendsto (fun p : ℕ => (k p:ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp k_atTop
  filter_upwards [k_pos,ht.eventually (eventually_ge_atTop c),
    ht.eventually (eventually_ge_atTop (|C|/ε))] with p hk hkc he
  intro h
  have hk' : (0:ℝ) < k p := (hb.trans hc).trans_le hkc
  have hp : (k p:ℝ)^10 ≤ p := by
    have h₁ := (Nat.pow_le_pow_right hk (by decide : 10 ≤ 20)).trans (k_le p)
    exact_mod_cast h₁.trans ((Nat.le_self_pow (by decide : 20 ≠ 0) _).trans (scale_le p))
  have hp' : (0:ℝ) < p := (pow_pos hk' 10).trans_le hp
  have hbound := (hC (c*k p*p)).trans
    (mul_le_mul_of_nonneg_right (le_abs_self C) (Real.sqrt_nonneg _))
  apply le_trans (mul_le_mul_of_nonneg_left
    ((error_upper (mul_lt_mul_of_pos_right hc hk') p h).trans
      (div_le_div_of_nonneg_right hbound hp'.le)) (by positivity))
  have hC' : |C| ≤ k p * ε := (div_le_iff₀ hε).mp he
  rw [← mul_div_assoc, div_le_iff₀ hp']
  calc
    _ ≤ (k p:ℝ)^3 * (k p * ε * Real.sqrt (c*k p*p)) := by gcongr
    _ = ε * ((k p:ℝ)^4 * Real.sqrt (c*k p*p)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (root_error hk' hp hkc) hε.le

end A211384Vaughan
