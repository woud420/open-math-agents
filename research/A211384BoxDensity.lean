import A211384BoxCount

/-!
# Relative lower density of small prime-square unit steps

For any nondecreasing positive integral cap H(n)≤n^α eventually, α<1/4,
the fraction of primes q≤N with a unit step at q² and a(q²)≤H(q)a(q)²
has liminf zero. If there are infinitely many such primes p, the fraction
even tends to zero along all their squares N=p².
-/

noncomputable section
namespace A211384BoxPacking
open Finset Filter Topology Asymptotics A211384BoxUpper

theorem lower_pnt :
    ∀ᶠ N : ℕ in atTop, (1/2:ℝ) ≤ (N.primeCounting:ℝ) / ((N:ℝ) / Real.log N) := by
  have h := Nat.isEquivalent_primeCounting
  rw [isEquivalent_iff_tendsto_one (by
    filter_upwards [eventually_gt_atTop 1] with x hx
    exact div_ne_zero (by linarith) (Real.log_pos hx).ne')] at h
  have h' := h.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  simpa only [Function.comp_def,Pi.div_apply,Nat.floor_natCast] using
    h'.eventually (le_mem_nhds (by norm_num : (1/2:ℝ) < 1))

theorem subpower {α ε : ℝ} (hα : α < 1) (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, 405 * (N:ℝ)^α < ε * N.primeCounting := by
  have h := (isLittleO_log_rpow_atTop (sub_pos.mpr hα)).tendsto_div_nhds_zero.comp
    (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [h.eventually_lt_const (by positivity : 0 < ε/810),
    lower_pnt,eventually_gt_atTop 1] with N h₁ h₂ h₃
  have hn : (1:ℝ) < N := by exact_mod_cast h₃
  have hp : 0 < (N:ℝ) := by linarith
  have hl := Real.log_pos hn
  change Real.log N / ((N:ℝ)^(1-α)) < ε/810 at h₁
  rw [Real.rpow_sub hp,Real.rpow_one,div_div_eq_mul_div,div_lt_iff₀ hp] at h₁
  rw [div_div_eq_mul_div,le_div_iff₀ hp] at h₂
  apply lt_of_mul_lt_mul_right _ hl.le
  linarith [mul_le_mul_of_nonneg_left h₂ hε.le]

theorem relative_at_low {H : ℕ → ℕ} (hm : Monotone H) (h₁ : ∀ q : ℕ, 0 < q → 0 < H q)
    {α : ℝ} (hα : α < 1/4) (hg : ∀ᶠ q : ℕ in atTop, (H q:ℝ) ≤ (q:ℝ)^α)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ p : ℕ in atTop, Low (H p) p →
      ((lowSet H (p^2)).card:ℝ) < ε * (p^2).primeCounting := by
  have hle : ∀ᶠ q : ℕ in atTop, H q ≤ q := by
    filter_upwards [hg,eventually_ge_atTop 1] with q hq hq₀
    have hq' := hq.trans (Real.rpow_le_rpow_of_exponent_le
      (by exact_mod_cast hq₀ : (1:ℝ) ≤ q) (by linarith : α ≤ 1))
    rw [Real.rpow_one] at hq'
    exact_mod_cast hq'
  have ht := tendsto_pow_atTop (by decide : 2 ≠ 0) (α:=ℕ)
  filter_upwards [count_power hm h₁ hle,ht.eventually hg,
    ht.eventually (subpower (by linarith : α+3/4 < 1) hε)] with p h₁ h₂ h₃
  intro hp
  have hp₀ := hp.1.pos
  have hp' : 0 < (p:ℝ) := by positivity
  apply lt_of_le_of_lt (h₁ hp)
  apply lt_of_le_of_lt _ h₃
  have hpow : ((p^2:ℕ):ℝ)^(3/4:ℝ) = w p := by
    rw [Nat.cast_pow,← Real.rpow_natCast_mul hp'.le,w]
    norm_num
  rw [Real.rpow_add (by positivity),hpow,← mul_assoc]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h₂ (by norm_num))
    (by unfold w; positivity)


theorem relative_frequently {H : ℕ → ℕ} (hm : Monotone H) (h₁ : ∀ q : ℕ, 0 < q → 0 < H q)
    {α : ℝ} (hα : α < 1/4) (hg : ∀ᶠ q : ℕ in atTop, (H q:ℝ) ≤ (q:ℝ)^α)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ᶠ N : ℕ in atTop, ((lowSet H N).card:ℝ) < ε * N.primeCounting := by
  by_cases hi : ∃ᶠ p : ℕ in atTop, Low (H p) p
  · exact (tendsto_pow_atTop (by decide : 2 ≠ 0)).frequently
      (hi.mp (relative_at_low hm h₁ hα hg hε))
  obtain ⟨B,hB⟩ := eventually_atTop.mp (not_frequently.mp hi)
  have ht := (tendsto_natCast_atTop_atTop (R:=ℝ)).comp Nat.tendsto_primeCounting
  apply Eventually.frequently
  filter_upwards [ht.eventually (eventually_gt_atTop (B/ε))] with N hN
  have hsub : lowSet H N ⊆ range B := by
    intro q hq
    exact mem_range.mpr (lt_of_not_ge fun h => hB q h (mem_lowSet.mp hq).2)
  have hle := card_le_card hsub
  rw [card_range] at hle
  apply lt_of_le_of_lt (by exact_mod_cast hle : ((lowSet H N).card:ℝ) ≤ B)
  rw [mul_comm]
  exact (div_lt_iff₀ hε).mp hN

theorem relative_liminf {H : ℕ → ℕ} (hm : Monotone H) (h₁ : ∀ q : ℕ, 0 < q → 0 < H q)
    {α : ℝ} (hα : α < 1/4) (hg : ∀ᶠ q : ℕ in atTop, (H q:ℝ) ≤ (q:ℝ)^α) :
    liminf (fun N : ℕ => ((lowSet H N).card:ℝ) / N.primeCounting) atTop = 0 := by
  have hlo : ∀ᶠ N : ℕ in atTop, (0:ℝ) ≤ ((lowSet H N).card:ℝ) / N.primeCounting :=
    .of_forall (fun _ => by positivity)
  have hhi : ∀ᶠ N : ℕ in atTop, ((lowSet H N).card:ℝ) / N.primeCounting ≤ 1 := by
    filter_upwards [Nat.tendsto_primeCounting.eventually (eventually_gt_atTop 0)] with N hN
    have hsub : lowSet H N ⊆ N.primesLE := fun q hq =>
      Nat.mem_primesLE.mpr ⟨(mem_lowSet.mp hq).1,(mem_lowSet.mp hq).2.1⟩
    have hle := card_le_card hsub
    rw [Nat.primesLE_card_eq_primeCounting] at hle
    rw [div_le_iff₀ (by positivity),one_mul]
    exact_mod_cast hle
  apply le_antisymm _ (le_liminf_of_le (isBoundedUnder_of_eventually_le hhi).isCoboundedUnder_ge hlo)
  apply le_of_forall_pos_le_add
  intro ε hε
  rw [zero_add]
  refine liminf_le_of_frequently_le ?_ (isBoundedUnder_of_eventually_ge hlo)
  apply (relative_frequently hm h₁ hα hg hε).mp
  filter_upwards [Nat.tendsto_primeCounting.eventually (eventually_gt_atTop 0)] with N hN
  exact fun h => (div_le_iff₀ (by positivity)).mpr h.le

theorem fixed_liminf {H : ℕ} (hH : 0 < H) :
    liminf (fun N : ℕ => ((lowSet (fun _ => H) N).card:ℝ) / N.primeCounting) atTop = 0 :=
  relative_liminf monotone_const (fun _ _ => hH) (by norm_num : (1/8:ℝ) < 1/4)
    (((tendsto_rpow_atTop (by norm_num : 0 < (1/8:ℝ))).comp
      tendsto_natCast_atTop_atTop).eventually (eventually_ge_atTop (H:ℝ)))

end A211384BoxPacking
