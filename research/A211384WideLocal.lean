import A211384WideWindow

/-!
# A local obstruction to short windows

There is no asymptotic growth hypothesis. A short window forces either
a sudden logarithmic increase between the lower half and the square,
or a nearly flat logarithmic doubling somewhere between p and p².
-/

noncomputable section
namespace A211384Wide
open Filter Topology A211384BoxUpper
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1
set_option maxHeartbeats 2000000

def doubling (β : ℝ) (p : ℕ) : Prop :=
  ∀ i : ℕ, p ≤ i → 2*i ≤ p^2 → β*L i ≤ L (2*i)

private theorem iter {β : ℝ} (hl : 1<β) {p i : ℕ} (h : doubling β p)
    (hi : p≤ i) (k : ℕ) (hk : 2^k*i≤p^2) : β^k*L i≤L (2^k*i) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ',mul_assoc] at hk ⊢
    rw [pow_succ',mul_assoc]
    have h₀ : i≤2^k*i := Nat.le_mul_of_pos_left _ (by positivity)
    exact (mul_le_mul_of_nonneg_left (ih (by omega)) (by linarith)).trans
      (h _ (hi.trans h₀) hk)

private theorem coarse {β : ℝ} (hl : 1<β) {p i : ℕ} (hp : 2≤p)
    (h : doubling β p) (hi : p≤ i) (hi' : i≤p^2) :
    L i * ((p:ℝ)^2)^Real.logb 2 β ≤ β*L (p^2)*(i:ℝ)^Real.logb 2 β := by
  let α := Real.logb 2 β
  have ha : 0<α := Real.logb_pos (by norm_num) hl
  have hi₀ : 0< i := by omega
  have h₀ : (1:ℝ)≤(p:ℝ)^2/i := (le_div_iff₀ (by positivity)).mpr
    (by rw [one_mul]; exact_mod_cast hi')
  obtain ⟨k,hk,hk'⟩ := exists_nat_pow_near h₀ (show (1:ℝ)<2 by norm_num)
  rw [le_div_iff₀ (by positivity)] at hk
  rw [div_lt_iff₀ (by positivity)] at hk'
  have h₁ := iter hl h hi k (by exact_mod_cast hk)
  have h₂ := Lmono (show 0<2^k*i by positivity) (show 2^k*i≤p^2 by exact_mod_cast hk)
  have h₃ := L_pos (show 1< i by omega)
  have h₄ := Real.rpow_le_rpow (by positivity) hk'.le ha.le
  rw [Real.mul_rpow (by positivity) (by positivity),←Real.rpow_natCast_mul (by norm_num : (0:ℝ)≤2),
    mul_comm (↑(k+1):ℝ),Real.rpow_mul_natCast (by norm_num),
    show (2:ℝ)^α=β by exact Real.rpow_logb (by norm_num) (by norm_num) (by linarith),
    pow_succ' β] at h₄
  refine (mul_le_mul_of_nonneg_left h₄ h₃.le).trans ?_
  calc
    _ = β*(β^k*L i)*(i:ℝ)^α := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (h₁.trans h₂) (by linarith)) (by positivity)

theorem doubling_envelope {β : ℝ} (hl : 1<β) {p : ℕ} (hp : 2≤p)
    (h : doubling β p) : envelope (Real.logb 2 β/2) β (p^2) := by
  intro i hi hi'
  let α := Real.logb 2 β/2
  have hl₀ : 0<β := by linarith
  have ha : 0<α := half_pos (Real.logb_pos (by norm_num) hl)
  have hn := L_pos (show 1<p^2 by nlinarith)
  have h₀ (n : ℕ) : ((n:ℝ)^2)^α=(n:ℝ)^(Real.logb 2 β) := by
    rw [←Real.rpow_natCast_mul (by positivity)]
    congr 1
    unfold α
    norm_num
    ring
  have h₁ (j : ℕ) (hj : p≤j) (hj' : j≤p^2) :
      L j * (p:ℝ)^(Real.logb 2 β) ≤ β*L (p^2) * (j:ℝ)^α := by
    have h₂ := coarse hl hp h hj hj'
    have h₃ : ((p:ℝ)^2)^Real.logb 2 β=((p:ℝ)^Real.logb 2 β)^2 := by
      rw [←Real.rpow_natCast_mul (by positivity),mul_comm (↑(2:ℕ):ℝ),
        Real.rpow_mul_natCast (by positivity)]
    have h₄ : (j:ℝ)^α ≤ (p:ℝ)^Real.logb 2 β := by
      rw [←h₀]
      exact Real.rpow_le_rpow (by positivity) (by exact_mod_cast hj') ha.le
    have h₅ : (j:ℝ)^Real.logb 2 β=((j:ℝ)^α)^2 := by
      rw [←h₀,←Real.rpow_natCast_mul (by positivity),mul_comm (↑(2:ℕ):ℝ),
        Real.rpow_mul_natCast (by positivity)]
    apply le_of_mul_le_mul_right _ (by positivity : 0<(p:ℝ)^Real.logb 2 β)
    rw [mul_assoc,←sq,←h₃,mul_assoc (β * _)]
    refine h₂.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    rw [h₅,sq]
    exact mul_le_mul_of_nonneg_left h₄ (by positivity)
  rw [Nat.cast_pow,h₀]
  rcases le_total p i with hi₀|hi₀
  · exact h₁ i hi₀ hi'
  have h₂ := coarse hl hp h (le_refl p) (by nlinarith)
  have h₃ : L p * (p:ℝ)^Real.logb 2 β ≤ β*L (p^2) := by
    apply le_of_mul_le_mul_right _ (by positivity : 0<(p:ℝ)^Real.logb 2 β)
    rw [mul_assoc,←sq,←Real.rpow_mul_natCast (by positivity),mul_comm (Real.logb 2 β),
      Real.rpow_natCast_mul (by positivity)]
    exact h₂
  have h₄ := Lmono hi hi₀
  have h₅ : 1≤(i:ℝ)^α := Real.one_le_rpow (by exact_mod_cast hi) ha.le
  exact (mul_le_mul_of_nonneg_right h₄ (by positivity)).trans
    (h₃.trans (le_mul_of_one_le_right (by positivity) h₅))


theorem wide_doubling {β ε : ℝ} (hb : 1<β) (he : 0<ε) :
    ∀ᶠ p : ℕ in atTop, doubling β p → (1+ε)*L (p^2)≤2*L (lower p) →
      (1-1/β)*L (p^2) ≤ Real.log (window p:ℝ)+Real.log 2 := by
  have h₀ : 0<Real.logb 2 β/2 := half_pos (Real.logb_pos (by norm_num) hb)
  have hb₀ : 0<β := by linarith
  filter_upwards [forced_growth (δ:=1-1/β) h₀ he hb₀,eventually_ge_atTop 100]
    with p h hp hD hL
  obtain ⟨hl,heq,_,_,hhi⟩ := bounds hp
  refine h (doubling_envelope hb (by omega) hD) hL ?_
  have h₁ := (hD (half p) (by omega) hhi).trans (Lmono (by omega) hhi)
  rw [sub_sub_cancel,div_mul_eq_mul_div,one_mul,le_div_iff₀ hb₀,mul_comm]
  exact h₁

theorem wide_power {β ε : ℝ} (hb : 1<β) (he : 0<ε) (D : ℕ) :
    ∀ᶠ p : ℕ in atTop, doubling β p → (1+ε)*L (p^2)≤2*L (lower p) →
      a p^D<window p := by
  have hb₀ : 0<β := by linarith
  have hd : 0<1-1/β := sub_pos.mpr ((div_lt_one hb₀).mpr hb)
  obtain ⟨k,hk⟩ := pow_unbounded_of_one_lt (((D:ℝ)+1)/(1-1/β)) hb
  rw [div_lt_iff₀ hd] at hk
  filter_upwards [wide_doubling hb he,eventually_ge_atTop 100,eventually_ge_atTop (2^k),
    L_atTop.eventually (eventually_gt_atTop (Real.log 2))]
    with p hw hp hp' hl hD hL
  have h₁ : 2^k*p≤p^2 := by rw [sq]; exact Nat.mul_le_mul_right _ hp'
  have h₂ := (iter hb hD le_rfl k h₁).trans (Lmono (by positivity) h₁)
  have h₃ := mul_le_mul_of_nonneg_left h₂ hd.le
  have h₄ := mul_lt_mul_of_pos_right hk (L_pos (show 1<p by omega))
  have h₅ : D * L p < Real.log (window p:ℝ) := by
    linarith only [hl,h₃,h₄,hw hD hL]
  have h₆ : (a p:ℝ)^D<window p := by
    have ha := pos p (by omega)
    have hw₀ : 0<window p := Nat.sub_pos_of_lt (SuperGrowth.increasing
      (by rw [sq]; exact Nat.mul_lt_mul_of_pos_left (by omega) (by omega)))
    rw [←Real.log_lt_log_iff (by positivity) (by positivity),Real.log_pow]
    exact h₅
  exact_mod_cast h₆

theorem local_obstruction {β ε : ℝ} (hb : 1<β) (he : 0<ε) (D : ℕ) :
    ∀ᶠ p : ℕ in atTop, window p ≤ a p^D →
      2*L (lower p)<(1+ε)*L (p^2) ∨
      ∃ i : ℕ, p≤ i ∧ 2*i≤p^2 ∧ L (2*i)<β*L i := by
  filter_upwards [wide_power hb he D] with p h hw
  by_contra! he'
  exact hw.not_gt (h (fun i hi hi' => he'.2 i hi hi') he'.1)

#print axioms wide_doubling
#print axioms wide_power
#print axioms local_obstruction
end A211384Wide
