import A211384BoxEffective

/-!
# Explicit prime bands for the square bound

Chebyshev's bounds select a single narrow band and give a lower
bound for its weight. In that band every requested normalized offset
in [1/20,3/4] is hit just below its target.
-/

noncomputable section
namespace A211384Effective
open A211384Box Finset
set_option maxHeartbeats 1800000

theorem broad {b : ℝ} {p : ℕ} (hb : 1 ≤ b) (hp : Large p) :
    b/4 ≤ W b (3*b) p := by
  have h₀ : (0:ℝ)<p := lt_of_lt_of_le (by norm_num) hp.bound
  have h₁ := le_mul_of_one_le_left h₀.le hb
  have h₂ := hp.bound.trans (le_mul_of_one_le_left h₀.le (by linarith : 1≤3*b))
  have h₃ := (by norm_num : (1:ℝ)≤10^180).trans h₂
  rw [mass_eq (by linarith : b < 3*b),le_div_iff₀ h₀]
  have h₄ := Chebyshev.theta_le_log4_mul_x (by linarith : 0 ≤ b*p)
  rw [show (4:ℝ)=2*2 by norm_num,Real.log_mul (by norm_num) (by norm_num)] at h₄
  have hl := mul_le_mul_of_nonneg_left Real.log_two_gt_d9.le
    (by linarith only [h₃] : 0≤3*b*p-1)
  have hu := mul_le_mul_of_nonneg_right Real.log_two_lt_d9.le (by linarith : 0 ≤ b*p)
  linarith only [theta_gap h₂,h₄,Chebyshev.theta_ge' h₃,hl,hu,h₃,h₂]

def Dense (p : ℕ) (b : ℝ) : Prop :=
  120 ≤ b ∧ b+1/10000 ≤ 360 ∧ 1/10^6 ≤ W b (b+1/10000) p

theorem dense {p : ℕ} (hp : Large p) : ∃ b : ℝ, Dense p b := by
  by_contra! h
  let B (i : ℕ) : ℝ := 120+i/10000
  let Z (b : ℝ) : ℝ := Chebyshev.theta (b*p)/p
  have he {b c : ℝ} (hc : b<c) : W b c p = Z c - Z b := by
    unfold Z
    rw [mass_eq hc,sub_div]
  have hu (i : ℕ) (hi : i≤2400000) : Z (B i) ≤ Z 120 + i/10^6 := by
    induction i with
    | zero => simp [B]
    | succ i ih =>
      have h₀ : (i:ℝ)+1 ≤ 2400000 := by exact_mod_cast hi
      have h₁ : B (i+1) = B i + 1/10000 := by unfold B;push_cast;ring
      have h₂ : W (B i) (B i+1/10000) p < 1/10^6 := by
        by_contra! hn
        exact h (B i) ⟨by unfold B;linarith [Nat.cast_nonneg (α:=ℝ) i],
          by unfold B;linarith,hn⟩
      rw [he (by linarith)] at h₂
      rw [h₁,Nat.cast_add,Nat.cast_one]
      linarith only [h₂,ih (by omega)]
  have h₁ := hu 2400000 (le_refl _)
  have h₂ := broad (by norm_num : (1:ℝ) ≤ 120) hp
  rw [he (by norm_num), show (3:ℝ)*120=360 by norm_num] at h₂
  rw [show B 2400000=360 by norm_num [B]] at h₁
  norm_num at h₁ h₂
  linarith

theorem first_prime {p : ℕ} (hp : Large p) :
    ∃ t : ℕ, t.Prime ∧ 2*p < t ∧ t ≤ 6*p ∧ p ≤ 20*(p^2%t) ∧ 4*(p^2%t) ≤ p := by
  have hw : 1/10^6 ≤ W 2 6 p := by
    have := broad (by norm_num : (1:ℝ)≤2) hp
    norm_num at this
    linarith
  obtain ⟨t,ht,hl,hu⟩ := band_hit (x:=1/30) (by norm_num) (by norm_num)
    (by norm_num) hp hw (by norm_num) (by norm_num)
  obtain ⟨hpr,h₂,h₆⟩ := prime_mem (by norm_num) ht
  have ht₀ : (0:ℝ)<t := by exact_mod_cast hpr.pos
  unfold frac at hl hu
  rw [lt_div_iff₀ ht₀] at hl
  rw [div_lt_iff₀ ht₀] at hu
  refine ⟨t,hpr,by exact_mod_cast h₂,by exact_mod_cast h₆,?_,?_⟩
  · exact_mod_cast (show (p:ℝ) ≤ 20*(p^2%t:ℕ) by linarith)
  · exact_mod_cast (show 4*((p^2%t:ℕ):ℝ) ≤ p by linarith)

theorem hit {p : ℕ} {b y : ℝ} (hp : Large p) (hb : Dense p b)
    (hl : 1/20 ≤ y) (hu : y ≤ 3/4) :
    ∃ u : ℕ, u.Prime ∧ b*p < u ∧ (u:ℝ) ≤ (b+1/10000)*p ∧
      (y-1/5000)*p ≤ (p^2%u:ℕ) ∧ ((p^2%u:ℕ):ℝ) ≤ y*p := by
  obtain ⟨hb,hb',hw⟩ := hb
  let x := (y-1/10000)/b
  have hb₀ : 0 < b := by linarith
  have hx : 1/10^7 < x := (lt_div_iff₀ hb₀).mpr (by linarith)
  have hx' : x ≤ 1/100 := (div_le_iff₀ hb₀).mpr (by linarith)
  obtain ⟨u,ht,h₁,h₂⟩ := band_hit (by linarith) (by linarith)
    hb' hp hw hx (by linarith)
  obtain ⟨hpr,hu₁,hu₂⟩ := prime_mem hb₀ ht
  have ht₀ : (0:ℝ)<u := by exact_mod_cast hpr.pos
  unfold frac at h₁ h₂
  rw [lt_div_iff₀ ht₀] at h₁
  rw [div_lt_iff₀ ht₀] at h₂
  have he : x*b=y-1/10000 := div_mul_cancel₀ _ hb₀.ne'
  refine ⟨u,hpr,hu₁,hu₂,?_,?_⟩
  · have h₃ := mul_le_mul_of_nonneg_left hu₁.le (sub_nonneg.mpr hx.le)
    apply le_trans _ (h₃.trans h₁.le)
    rw [←mul_assoc]
    exact mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg _)
  · have h₃ := mul_le_mul_of_nonneg_left hu₂ (by linarith : 0≤x+1/10^7)
    apply le_trans (h₂.le.trans h₃)
    rw [←mul_assoc]
    exact mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg _)

end A211384Effective
