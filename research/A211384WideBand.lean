import A211384WidePower

/-!
# Late doubling restrictions

If the last p indices have width at most a(p)^D, then logarithmic
doubling is nearly flat somewhere in [p²/C,p²] or nearly doubles
at the very end. C depends only on the quantitative thresholds.
-/

noncomputable section
namespace A211384Wide
open Finset Filter Topology A211384BoxUpper
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1
set_option maxHeartbeats 2200000
set_option exponentiation.threshold 1500

def band (p k : ℕ) (β : ℝ) : Prop :=
  ∀ i : ℕ, p^2 / 2^k ≤ i → 2*i ≤ p^2 → β*L i ≤ L (2*i)

private theorem band_iter {p k : ℕ} {β : ℝ} (hb : 1<β) (hd : band p k β)
    (j : ℕ) (hj : j≤k) : β^j*L (p^2/2^k) ≤ L (2^j*(p^2/2^k)) := by
  induction j with
  | zero => simp
  | succ j ih =>
    have h₀ := Nat.le_mul_of_pos_left (p^2/2^k) (show 0<2^j by positivity)
    have h₁ := (Nat.mul_le_mul_right (p^2/2^k)
      (Nat.pow_le_pow_right (show 0<2 by decide) hj)).trans (Nat.mul_div_le ..)
    rw [pow_succ',mul_assoc] at h₁ ⊢
    rw [pow_succ' 2,mul_assoc]
    exact (mul_le_mul_of_nonneg_left (ih (by omega)) (by linarith)).trans
      (hd _ h₀ h₁)

theorem band_control {p k y : ℕ} {β : ℝ} (hb : 1<β) (hd : band p k β)
    (hp : (2^k)^300 ≤ p) (hy : 0<y) (hy' : y^300<p^599) :
    β^k*L y ≤ L (p^2) := by
  have h₀ : y≤p^2/2^k := by
    rw [Nat.le_div_iff_mul_le (by positivity)]
    by_contra! h
    have h₁ := Nat.pow_le_pow_left h.le 300
    rw [mul_pow,←pow_mul] at h₁
    have h₂ := Nat.mul_lt_mul_of_lt_of_le hy' hp (lt_of_lt_of_le (by positivity) hp)
    rw [←pow_succ] at h₂
    exact h₂.not_ge h₁
  have h₁ := band_iter hb hd k le_rfl
  have h₂ : 0<(2^k)*(p^2/2^k) := Nat.mul_pos (by positivity) (hy.trans_le h₀)
  exact (mul_le_mul_of_nonneg_left (Lmono hy h₀) (by positivity)).trans
    (h₁.trans (Lmono h₂ (Nat.mul_div_le ..)))

private theorem drop_log {p y : ℕ} (hp : 2^147≤p) (hy : 0<y)
    (h : a (lower p)^2 < a (p^2)*a y^600) :
    2*L (lower p)< L (p^2) + 600 * L y := by
  obtain ⟨h₀,_⟩ := bounds (show 100≤p by omega)
  have h₁ := pos (lower p) (by omega)
  have h₂ := pos (p^2) (by positivity)
  have h₃ := pos y hy
  have h₄ := Real.log_lt_log (by positivity : (0:ℝ)<(a (lower p):ℝ)^2)
    (by exact_mod_cast h : (a (lower p):ℝ)^2 < a (p^2)*(a y:ℝ)^600)
  rw [Real.log_pow,Real.log_mul (by positivity) (by positivity),Real.log_pow] at h₄
  norm_num at h₄
  exact h₄

theorem band_width {p k : ℕ} {β ε : ℝ}
    (hp : 2^147≤p) (hp' : (2^k)^300≤p) (hb : 1<β)
    (he : 0<ε) (hk : 600≤ε*β^k) (hd : band p k β)
    (hl : (1+ε)*L (p^2)≤2*L (lower p)) :
    a (p^2) ≤ (a (half p)+1)*window p := by
  rcases power_width hp with h|⟨y,hy,hy',h⟩
  · exact h
  have h₀ := band_control hb hd hp' hy hy'
  have h₁ : 0≤L y := Real.log_nonneg (by exact_mod_cast pos y hy)
  have h₂ := drop_log hp hy h
  linarith only [h₂,hl,mul_le_mul_of_nonneg_left h₀ he.le,
    mul_le_mul_of_nonneg_right hk h₁]


private theorem low_cost {p D : ℕ} (hp : 100≤p)
    (h : a (p^2) ≤ (a (half p)+1)*window p) (hw : window p ≤ a p^D) :
    L (p^2) ≤ L (half p)+(D+1:ℝ)*L p := by
  obtain ⟨h₀,h₁,_⟩ := bounds hp
  have h₂ := pos (half p) (by omega)
  have h₃ := pos p (by omega)
  have h₄ : 2≤a p := le_trans (show 2≤p by omega) (SuperGrowth.increasing.id_le p)
  have h₅ : a (half p)+1≤a (half p)*a p := by
    have h₆ := Nat.mul_le_mul_left (a (half p)) h₄
    omega
  have h₆ : a (p^2)≤a (half p)*a p^(D+1) := by
    rw [pow_succ' (a p),←mul_assoc]
    exact h.trans (Nat.mul_le_mul h₅ hw)
  have h₇ := Real.log_le_log (by exact_mod_cast pos (p^2) (by positivity) : (0:ℝ)<a (p^2))
    (by exact_mod_cast h₆ : (a (p^2):ℝ)≤a (half p)*(a p:ℝ)^(D+1))
  rw [Real.log_mul (by positivity) (by positivity),Real.log_pow,Nat.cast_add,Nat.cast_one] at h₇
  exact h₇

theorem band_obstruction {p k D : ℕ} {β ε : ℝ}
    (hp : 2^147≤p) (hp' : (2^k)^300≤p) (hb : 1<β)
    (he : 0<ε) (hk : 600≤ε*β^k) (hk' : 0<k) (hkD : D+1 < (1-1/β)*β^k)
    (hw : window p≤a p^D) :
    2*L (lower p) < (1+ε)*L (p^2) ∨
    ∃ i : ℕ, p^2/2^k ≤ i ∧ 2*i≤p^2 ∧ L (2*i)<β*L i := by
  by_contra! h
  have hd : band p k β := h.2
  have h₀ := low_cost (show 100≤p by omega) (band_width hp hp' hb he hk hd h.1) hw
  have h₁ : p^300 < p^599 := Nat.pow_lt_pow_right (by omega) (by decide)
  have h₂ := band_control hb hd hp' (show 0<p by omega) h₁
  obtain ⟨h₃,h₄,_,_,h₅⟩ := bounds (show 100≤p by omega)
  have h₆ : p^2/2^k ≤ half p :=
    Nat.div_le_div_left (Nat.le_self_pow (by omega) _) (by decide)
  have h₇ := (hd _ h₆ h₅).trans (Lmono (by omega) h₅)
  have hb₀ : 0<β := by linarith
  have h₈ : L (half p) ≤ 1/β*L (p^2) := by
    rw [div_mul_eq_mul_div,one_mul,le_div_iff₀ hb₀,mul_comm];exact h₇
  have h₉ := mul_lt_mul_of_pos_right hkD (L_pos (show 1<p by omega))
  have hd' : 0<1-1/β := sub_pos.mpr ((div_lt_one hb₀).mpr hb)
  linarith only [h₀,h₈,h₉,mul_le_mul_of_nonneg_left h₂ hd'.le]

theorem band_eventual {β ε : ℝ} (hb : 1<β) (he : 0<ε) (D : ℕ) :
    ∃ k, ∀ᶠ p : ℕ in atTop, window p≤a p^D →
      2*L (lower p) < (1+ε)*L (p^2) ∨
      ∃ i : ℕ, p^2/2^k ≤ i ∧ 2*i≤p^2 ∧ L (2*i)<β*L i := by
  have hb₀ : 0<β := by linarith
  have hd : 0<1-1/β := sub_pos.mpr ((div_lt_one hb₀).mpr hb)
  have h₀ := tendsto_pow_atTop_atTop_of_one_lt hb
  obtain ⟨k,h₁,h₂,h₃⟩ := ((eventually_gt_atTop (0:ℕ)).and
    (((h₀.const_mul_atTop he).eventually (eventually_ge_atTop 600)).and
      ((h₀.const_mul_atTop hd).eventually (eventually_gt_atTop (D+1:ℝ))))).exists
  refine ⟨k,?_⟩
  filter_upwards [eventually_ge_atTop (2^147),eventually_ge_atTop ((2^k)^300)]
    with p hp hp'
  exact band_obstruction hp hp' hb he h₂ h₁ h₃

#print axioms band_obstruction
#print axioms band_eventual
end A211384Wide
