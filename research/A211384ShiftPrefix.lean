import A211384ShiftGrowth

/-!
# Uniform estimate for the von Mangoldt sum

Adapt the estimates from A211384BoxScaled. At scale x = ⌊√(k p)⌋,
x² ≤ J = k p and J²⁰ ≤ K = scale p. This leaves room for the extra
four powers of x needed to bound each translated prime sum.
-/

noncomputable section
namespace A211384Shift
open Finset Filter Topology ArithmeticFunction A211384Box A211384Vaughan
open scoped ArithmeticFunction.zeta
set_option maxHeartbeats 1800000

theorem wider_I {c B x y z J : ℝ} {p K : ℕ} (hx : 1 ≤ x) (hj : 0 < J) (hk : x^24 * J ≤ K)
    (hB : 0 ≤ B) (hy : y ≤ B*x^9) (hz : z ≤ y * budget (c*x) p ^ 2 / K) :
    x^7*z ≤ B*(budget (c*x) p ^ 2 / J) := by
  have hx' : 0 < x := by linarith
  have hk' : (0:ℝ) < K := (mul_pos (pow_pos hx' 24) hj).trans_le hk
  calc
    _ ≤ x^7 * (B*x^9 * budget (c*x) p ^ 2 / K) := by
      apply mul_le_mul_of_nonneg_left (hz.trans _) (by positivity)
      gcongr
    _ ≤ _ := by
      field_simp
      have h₁ := (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hx (by decide : 16 ≤ 24)) hj.le).trans hk
      linarith only [mul_le_mul_of_nonneg_right h₁ (show 0 ≤ B*budget (x*c) p^2 by positivity)]

theorem wider_II {c B x y z J : ℝ} {p K : ℕ} (hc : 0 < c)
    (hx : 1 ≤ x) (hj : 0 < J) (hk : x^24 * J ≤ K) (hB : 0 ≤ B) (hy : y ≤ B*x^9)
    (hz : z^2 ≤ 2*(c*x)*(c*x+2*y)*(budget (c*x) p ^ 8 / K)) :
    (x^7*z)^2 ≤ 2*c*(c+2*B)*(budget (c*x) p ^ 8 / J) := by
  have hx' : 0 < x := by linarith
  have hk' : (0:ℝ) < K := (mul_pos (pow_pos hx' 24) hj).trans_le hk
  have h₁ : c*x+2*y ≤ (c+2*B)*x^9 := by
    rw [add_mul,mul_assoc]
    exact add_le_add (mul_le_mul_of_nonneg_left (le_self_pow₀ hx (by decide)) hc.le)
      (mul_le_mul_of_nonneg_left hy zero_le_two)
  calc
    _ ≤ (x^7)^2 * (2*(c*x)*((c+2*B)*x^9)*(budget (c*x) p ^ 8 / K)) := by
      rw [mul_pow]
      apply mul_le_mul_of_nonneg_left (hz.trans _) (sq_nonneg _)
      have hb := budget_pos (c*x) p
      gcongr
    _ ≤ _ := by
      field_simp
      have h₂ := (le_refl _).trans hk
      linarith only [mul_le_mul_of_nonneg_right h₂ (show 0 ≤ budget (x*c) p^8 by positivity)]

theorem wave_wider {b c A x ε J : ℝ} {p K : ℕ} {h : ℤ} (hb : 0 < b) (hc : b < c)
    (hx : 1 ≤ x) (hf : |(h:ℝ)| ≤ A*x^4) (hh : h ≠ 0) (hK : 0 < K) (hp : K^20 ≤ p)
    (hj : 0 < J) (hk : x^24 * J ≤ K) (hs : K^2 ≤ ⌊b*x*p⌋₊) (hε : 0 < ε)
    (hu : envelopeC b c A * (budget (c*x) p ^ 2 / J) ≤ ε)
    (hv : 2*c*(c+2*envelopeC b c A)*(budget (c*x) p ^ 8 / J) ≤ ε^2) :
    x^7*‖wave (b*x) (c*x) h p Λ‖ ≤ 4*ε := by
  have hx' : 0 < x := by linarith
  have hb' := mul_pos hb hx'
  have hc' := mul_lt_mul_of_pos_right hc hx'
  have hN := (show 1 ≤ K^2 from pow_pos hK 2).trans
    (hs.trans (Nat.floor_mono (mul_le_mul_of_nonneg_right hc'.le (Nat.cast_nonneg p))))
  obtain ⟨ht,ht'⟩ := control_C hb hc hx hf
  have hB := nonneg_of_mul_nonneg_left ((typeIConstant_nonneg hb' hc' h).trans ht)
    (pow_pos hx' 9)
  have h₁ := (wider_I hx hj hk hB ht (log_bound hb' hc' hh hK hp)).trans hu
  have h₂ := (wider_I hx hj hk hB ht (pair_bound hb' hc' hh hK hp)).trans hu
  have bound (δ : ℕ) (f g : ℕ → ℝ) (h₁ : moment ⌊c*x*p⌋₊ f ≤ budget (c*x) p ^ 4)
      (h₂ : moment ⌊c*x*p⌋₊ g ≤ budget (c*x) p ^ 4) :
      x^7 * ‖triangle (b*x) (c*x) h p K δ f g‖ ≤ ε := by
    have h₃ := (wider_II (hb.trans hc) hx hj hk hB ht'
      (triangle_bound hb' hc' hh hK hp δ h₁ h₂)).trans hv
    nlinarith only [h₃,hε]
  have h₃ := bound 0 _ _ (longMu_budget (K^2) hN) (high_budget (K^2) hN)
  have h₄ := bound 1 _ _ (high_budget (K^2) hN) (longMu_budget (K^2) hN)
  rw [wave_split _ _ hs,wave_mul,wave_mul,wave_mul,long_split]
  refine (mul_le_mul_of_nonneg_left
    ((norm_add_le ..).trans (add_le_add (norm_sub_le ..) (norm_add_le ..))) (by positivity)).trans ?_
  linarith only [h₁,h₂,h₃,h₄]

def x (n : ℕ) := (k n).sqrt

theorem x_atTop : Tendsto x atTop atTop := by
  apply tendsto_atTop.2
  intro b
  filter_upwards [k_atTop.eventually (eventually_ge_atTop (b*b))] with n h
  exact Nat.le_sqrt.mpr h

theorem x_pos : ∀ᶠ n : ℕ in atTop, 0 < x n :=
  x_atTop.eventually (eventually_gt_atTop 0)

theorem x_real : Tendsto (fun n => (x n:ℝ)) atTop atTop :=
  tendsto_natCast_atTop_atTop.comp x_atTop

theorem x_le (n : ℕ) : x n ^ 2 ≤ k n := Nat.sqrt_le' _

theorem reserve {n : ℕ} (hx : 0 < x n) :
    (x n:ℝ)^24 * k n ≤ scale n := by
  have h := (Nat.le_self_pow (by decide : 2 ≠ 0) _).trans (x_le n)
  have h₀ := hx.trans_le h
  have h₁ : x n ^ 24 ≤ k n ^ 12 := by
    apply (Nat.pow_le_pow_right hx (by decide : 24 ≤ 2*12)).trans
    rw [pow_mul]
    exact Nat.pow_le_pow_left (x_le n) 12
  have h₂ := Nat.mul_le_mul_right (k n) h₁
  rw [← pow_succ] at h₂
  exact_mod_cast h₂.trans ((Nat.pow_le_pow_right h₀ (by decide : 13 ≤ 20)).trans (k_le n))

theorem envelope_le {b c d A : ℝ} (hb : 0 < b) (hc : b < d) (hd : d ≤ c) (hA : 0 ≤ A) :
    0 ≤ envelopeC b d A ∧ envelopeC b d A ≤ envelopeC b c A := by
  have h₁ : 0 < d := hb.trans hc
  have h₂ : 0 < envelope b d A := by unfold envelope; positivity
  have h₃ : envelope b d A ≤ envelope b c A := by unfold envelope; gcongr
  have h₄ : 0 < envelope b c A := h₂.trans_le h₃
  unfold envelopeC
  refine ⟨(mul_pos (reciprocalConstant_pos h₂) hb).le,?_⟩
  unfold reciprocalConstant
  gcongr

theorem budget_le {c d : ℝ} {p : ℕ} (hd : d ≤ c) :
    budget d p ≤ budget c p := by
  unfold budget
  gcongr

theorem wave_prefix {b c ε : ℝ} {A : ℕ} (hb : 0 < b) (hc : b < c) (hε : 0 < ε) :
    ∀ᶠ p : ℕ in atTop, ∀ d : ℝ, b < d → d ≤ c → ∀ h : ℤ,
      h ≠ 0 → |h| ≤ (A:ℤ)*(x p:ℤ)^4 →
      (x p:ℝ)^7 * ‖wave (b*x p) (d*x p) h p Λ‖ ≤ ε := by
  have h₀ : 0 < ε/4 := by positivity
  have hc' := hb.trans hc
  let B := envelopeC b c A
  filter_upwards [x_pos,k_pos,scale_pos,cutoff b hb,
    budget_k_small hc' h₀ B 2,
    budget_k_small hc' (pow_pos h₀ 2) (2*c*(c+2*B)) 8]
    with p hx hk hK hs hu hv d h₁ h₂ h hh hf
  have hx' : (1:ℝ) ≤ x p := by exact_mod_cast hx
  have hf' : |(h:ℝ)| ≤ A*(x p:ℝ)^4 := by exact_mod_cast hf
  have hs' : scale p ^ 2 ≤ ⌊b*x p*p⌋₊ :=
    hs.trans (Nat.floor_mono (mul_le_mul_of_nonneg_right
      (le_mul_of_one_le_right hb.le hx') (Nat.cast_nonneg p)))
  have h₃ := envelope_le (A:=(A:ℝ)) hb h₁ h₂ (by positivity)
  have h₄ : budget (d*x p) p ≤ budget (c*k p) p := by
    apply budget_le
    apply mul_le_mul h₂ _ (by positivity) hc'.le
    exact_mod_cast (Nat.le_self_pow (by decide : 2 ≠ 0) _).trans (x_le p)
  have hpos := budget_pos (d*x p) p
  have he := h₃.1
  have hd : 0 < d := hb.trans h₁
  have h₅ : envelopeC b d A ≤ B := h₃.2
  have h₆ : 0 ≤ B := he.trans h₅
  apply (wave_wider hb h₁ hx' hf' hh hK (scale_le p) (by positivity : (0:ℝ) < k p)
    (reserve hx) hs' h₀ _ _).trans (by linarith)
  · apply le_trans _ hu
    gcongr
  · apply le_trans _ hv
    gcongr

end A211384Shift
