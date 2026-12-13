import A211384Gram
import A211384BoxTriangle

/-!
# Correlations of two rows in the same short block

Only the common interval of the two rows survives. When it is nonempty,
the larger row index is at most the square root of the upper endpoint.
This keeps the off-diagonal estimate uniform over the blocks.
-/

noncomputable section
namespace A211384Vaughan
open Finset A211384Box
open scoped ComplexConjugate

set_option maxHeartbeats 1600000

variable {b c : ℝ} {p K δ d e N j : ℕ} {h : ℤ}

theorem S_subset (hK : 0 < K) : S K N j ⊆ Ico (j*K) (j*K+K) := by
  intro d hd
  rw [← (mem_filter.mp hd).2]
  exact mem_Ico.mpr ⟨Nat.div_mul_le_self d K, Nat.lt_div_mul_add hK⟩

theorem S_card (hK : 0 < K) : (S K N j).card ≤ K := by
  apply (card_le_card (S_subset hK)).trans
  rw [Nat.card_Ico]
  omega

theorem S_gap (hK : 0 < K) (hd : d ∈ S K N j) (he : e ∈ S K N j) :
    e ≤ d+K := by
  have h₁ := mem_Ico.mp (S_subset hK hd)
  have h₂ := mem_Ico.mp (S_subset hK he)
  omega

theorem corr_eq (hd : K^2 < d) (he : K^2 < e) (g : ℕ → ℝ) :
    corr (Ioc 0 ⌊c*p⌋₊) (F b c h p K δ g) d e =
      (g d:ℂ)*(g e:ℂ)*∑ m ∈ J b c p δ d ∩ J b c p δ e,
        E (h*phase p (d*m)) * conj (E (h*phase p (e*m))) := by
  have hsub : J b c p δ d ∩ J b c p δ e ⊆ Ioc 0 ⌊c*p⌋₊ :=
    fun _ hm => J_mem (Nat.zero_le _ |>.trans_lt hd) (mem_inter.mp hm).1
  rw [corr,← sum_subset hsub, mul_sum]
  · apply sum_congr rfl
    intro m hm
    obtain ⟨hm₁,hm₂⟩ := mem_inter.mp hm
    simp only [F,ite_eq_left (And.intro hd hm₁),ite_eq_left (And.intro he hm₂),
      map_mul,Complex.conj_ofReal]
    ring
  · intro m _ hm
    rw [mem_inter] at hm
    by_cases ht : m ∈ J b c p δ d
    · simp [F,show m ∉ J b c p δ e from fun he' => hm ⟨ht,he'⟩]
    · simp [F,ht]

theorem corr_zero (hsmall : ¬K^2 < d ∨ ¬K^2 < e) (g : ℕ → ℝ) :
    corr (Ioc 0 ⌊c*p⌋₊) (F b c h p K δ g) d e = 0 := by
  rcases hsmall with ht|ht <;> simp [corr,F,ht]

theorem corr_diag (hc : 0 < c) (g : ℕ → ℝ) :
    ‖corr (Ioc 0 ⌊c*p⌋₊) (F b c h p K δ g) d d‖ ≤ c*p*(|g d|^2 / d) := by
  by_cases hd : K^2 < d
  · rw [corr_eq hd hd,inter_self,norm_mul,norm_mul,Complex.norm_real,Real.norm_eq_abs,
      ← sq]
    have hcard : ((J b c p δ d).card : ℝ) ≤ c*p / d := by
      apply le_trans _ (div_le_div_of_nonneg_right (Nat.floor_le (by positivity)) (by positivity))
      apply le_trans _ (Nat.cast_div_le (m:=⌊c*p⌋₊) (n:=d))
      rw [J,Nat.card_Ico, Nat.cast_le]
      unfold lower
      exact Nat.sub_le_iff_le_add.mpr (Nat.add_le_add_left (le_max_of_le_right (Nat.succ_pos _)) _)
    apply le_trans _ (show |g d|^2 * (c*p/d) ≤ c*p*(|g d|^2/d) by apply le_of_eq; ring)
    apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
    refine (norm_sum_le ..).trans ?_
    simpa [norm_mul] using hcard
  rw [corr_zero (Or.inl hd),norm_zero]
  positivity

theorem corr_off (hb : 0 < b) (hc : b < c) (hh : h ≠ 0) (hK : 0 < K)
    (hp : K^20 ≤ p) (hde : d < e) (he : e ≤ d+K) (g : ℕ → ℝ) :
    ‖corr (Ioc 0 ⌊c*p⌋₊) (F b c h p K δ g) d e‖ ≤
      (typeIIConstant b c (max c 1) h * p / K) * (|g d|^2/d + |g e|^2/e) := by
  have ht := typeIIConstant_nonneg hb hc (le_max_right c 1) h
  by_cases hd : K^2 < d
  case neg =>
    rw [corr_zero (Or.inl hd),norm_zero]
    positivity
  have hkd : K ≤ d := (Nat.le_self_pow (by decide : 2 ≠ 0) K).trans hd.le
  have hd' := hK.trans_le hkd
  have he' := hd'.trans hde
  rw [corr_eq hd (hd.trans hde),norm_mul,norm_mul,Complex.norm_real,Complex.norm_real,
    Real.norm_eq_abs,Real.norm_eq_abs]
  rcases (J b c p δ d ∩ J b c p δ e).eq_empty_or_nonempty with h₀|⟨m,hm⟩
  · rw [h₀,sum_empty,norm_zero,mul_zero]
    positivity
  have hep : (e:ℝ)^2 ≤ max c 1 * p := by
    obtain ⟨hem,htm⟩ := (mem_J he').mp (mem_inter.mp hm).2
    have hce : e^2 ≤ ⌊c*p⌋₊ := by
      rw [sq]
      exact (Nat.mul_le_mul_left e (by omega : e ≤ m)).trans (band_mem.mp htm).2
    have hc₀ := hb.trans hc
    apply le_trans _ (mul_le_mul_of_nonneg_right (le_max_left c 1) (Nat.cast_nonneg p))
    exact le_trans (by exact_mod_cast hce) (Nat.floor_le (by positivity))
  rw [J,J,Ico_inter_Ico]
  refine (mul_le_mul_of_nonneg_left
    (typeII hb hc (le_max_right c 1) hh hK hp hkd hde he hep
      (le_max_of_le_left (le_max_right _ _)) (min_le_left _ _)) (by positivity)).trans ?_
  have hw := weight_pair hd' hde (he.trans (Nat.add_le_add_left hkd d)) (g d) (g e)
  apply le_trans _ (mul_le_mul_of_nonneg_left hw (by positivity :
    0 ≤ typeIIConstant b c (max c 1) h * p / K))
  apply le_of_eq
  ring

theorem block_bound (hb : 0 < b) (hc : b < c) (hh : h ≠ 0) (hK : 0 < K)
    (hp : K^20 ≤ p) (g : ℕ → ℝ) (j : ℕ) :
    ∑ m ∈ Ioc 0 ⌊c*p⌋₊, ‖X b c h p K δ g j m‖^2 ≤
      (c+2*typeIIConstant b c (max c 1) h)*p*
        ∑ d ∈ S K ⌊c*p⌋₊ j, |g d|^2/d := by
  have ht := typeIIConstant_nonneg hb hc (le_max_right c 1) h
  rw [add_mul,mul_assoc 2]
  exact gram (F b c h p K δ g) (fun d => |g d|^2/d) hK (S_card hK)
    (by positivity) (fun _ _ => by positivity)
    (fun _ _ => corr_diag (hb.trans hc) g)
    (fun _ hd _ he hde => corr_off hb hc hh hK hp hde (S_gap hK hd he) g)

end A211384Vaughan
