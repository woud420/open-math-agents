import A211384BoxPacking

/-!
# Sparse prime-square unit steps with a small square term

For H fixed, count primes q≤p² with a unit step at q² and
a(q²)≤H a(q)². If p is itself one of these primes, the count is
O_H(p^(3/2)). More generally we allow the bound at q to grow with q.
-/

noncomputable section
namespace A211384BoxPacking
open Finset Filter Topology A211384BoxUpper A211384Vaughan SuperGrowth
open OMA.S_oeis_a211384

def lowSet (H : ℕ → ℕ) (N : ℕ) : Finset ℕ := by
  classical
  exact (Ioc 0 N).filter fun q => Low (H q) q

theorem mem_lowSet {H : ℕ → ℕ} {N q : ℕ} :
    q ∈ lowSet H N ↔ q ≤ N ∧ Low (H q) q := by
  classical
  rw [lowSet,mem_filter,mem_Ioc]
  exact ⟨fun h => ⟨h.1.2,h.2⟩,fun h => ⟨⟨h.2.1.pos,h.1⟩,h.2⟩⟩

theorem low_is_big {H : ℕ → ℕ} (hg : ∀ᶠ q : ℕ in atTop, H q ≤ q^2) :
    ∀ᶠ q : ℕ in atTop, Low (H q) q → Big q := by
  filter_upwards [hg,large_or_short 1] with q hq hu
  rintro ⟨hprime,hunit,hcap⟩
  rcases hu hprime hunit with h|h
  · exact h
  · have h₁ := h.2.1
    rw [pow_one,mul_pow] at h₁
    exact False.elim (h₁.not_ge (hcap.trans (Nat.mul_le_mul_right _ hq)))

theorem count_log {H : ℕ → ℕ} (hm : Monotone H) (h₁ : ∀ q : ℕ, 0 < q → 0 < H q)
    (hg : ∀ᶠ q : ℕ in atTop, H q ≤ q^2) :
    ∃ B : ℕ, ∀ p : ℕ, Low (H p) p →
      ((lowSet H (p^2)).card:ℝ) ≤ B +
        H (p^2) * (Real.log (H (p^2)) + 2*Real.log (H p) + 4*L p) := by
  classical
  obtain ⟨B,hB⟩ := eventually_atTop.mp (low_is_big hg)
  refine ⟨B,?_⟩
  intro p hp
  let T := lowSet H (p^2)
  let s := T.filter fun q => B ≤ q
  have hs : ∀ q ∈ s, 2 ≤ q ∧ q ≤ p^2 ∧ Big q ∧ a (q^2) ≤ H (p^2) * (a q)^2 := by
    intro q hq
    obtain ⟨ht,hb⟩ := mem_filter.mp hq
    obtain ⟨hle,hl⟩ := mem_lowSet.mp ht
    exact ⟨hl.1.two_le,hle,hB q hb hl,hl.2.2.trans (Nat.mul_le_mul_right _ (hm hle))⟩
  have hx := nested_count hp.1.pos (h₁ _ hp.1.pos) (h₁ _ (pow_pos hp.1.pos 2)) hp.2.2 hs
  have hc : #T ≤ B + #s := by
    have hsub : T ⊆ range B ∪ s := by
      intro q hq
      by_cases h : q < B
      · exact mem_union.mpr (.inl (mem_range.mpr h))
      exact mem_union.mpr (.inr (mem_filter.mpr ⟨hq,by omega⟩))
    exact (card_le_card hsub).trans ((card_union_le ..).trans (by rw [card_range]))
  exact le_trans (by exact_mod_cast hc : (#T:ℝ) ≤ (B:ℝ) + (#s:ℝ))
    (add_le_add_right hx _)

theorem count_power {H : ℕ → ℕ} (hm : Monotone H) (h₁ : ∀ q : ℕ, 0 < q → 0 < H q)
    (hg : ∀ᶠ q : ℕ in atTop, H q ≤ q) :
    ∀ᶠ p : ℕ in atTop, Low (H p) p →
      ((lowSet H (p^2)).card:ℝ) ≤ 405 * H (p^2) * w p := by
  obtain ⟨B,hB⟩ := count_log hm h₁ (hg.mono (fun q h => h.trans (Nat.le_self_pow (by decide) _)))
  filter_upwards [hg,(tendsto_pow_atTop (by decide : 2 ≠ 0)).eventually hg,
    eventually_ge_atTop B] with p h₀ h₂ hp
  intro hl
  have hp₀ := hl.1.pos
  have hp₁ : (1:ℝ) ≤ p := by exact_mod_cast hp₀
  have hC : (1:ℝ) ≤ H (p^2) := by exact_mod_cast h₁ _ (pow_pos hp₀ 2)
  have hle : (p:ℝ) ≤ w p := by
    rw [w]
    conv_lhs => rw [← Real.rpow_one (p:ℝ)]
    exact Real.rpow_le_rpow_of_exponent_le hp₁ (by norm_num)
  have he : Real.log (H p) ≤ w p := by
    have := Real.log_le_log (by exact_mod_cast h₁ p hp₀ : (0:ℝ) < H p)
      (by exact_mod_cast h₀ : (H p:ℝ) ≤ p)
    linarith [Real.log_le_sub_one_of_pos (by positivity : 0 < (p:ℝ))]
  have he' : Real.log (H (p^2)) ≤ 2*w p := by
    have ht := Real.log_le_log (by exact_mod_cast h₁ _ (pow_pos hp₀ 2) : (0:ℝ) < H (p^2))
      (by exact_mod_cast h₂ : (H (p^2):ℝ) ≤ (p:ℝ)^2)
    rw [Real.log_pow] at ht
    push_cast at ht
    linarith [Real.log_le_sub_one_of_pos (by positivity : 0 < (p:ℝ))]
  have hb : (B:ℝ) ≤ H (p^2) * w p :=
    le_trans (by exact_mod_cast hp : (B:ℝ) ≤ p)
      (hle.trans (le_mul_of_one_le_left (by linarith) hC))
  have h₃ := mul_le_mul_of_nonneg_left
    (show Real.log (H (p^2)) + 2*Real.log (H p) + 4*L p ≤ 404*w p by
      linarith [growth p]) (Nat.cast_nonneg (α:=ℝ) (H (p^2)))
  exact (hB p hl).trans (by linarith)

theorem fixed_count {H : ℕ} (hH : 0 < H) :
    ∀ᶠ p : ℕ in atTop, Low H p →
      ((lowSet (fun _ => H) (p^2)).card:ℝ) ≤ 405 * H * w p :=
  count_power monotone_const (fun _ _ => hH) (eventually_ge_atTop H)

end A211384BoxPacking
