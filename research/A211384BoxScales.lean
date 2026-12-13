import A211384BoxDensity

/-!
# Sparse intervals between dense clusters

Fix α≥0 and H(q)≤q^α eventually, and fix 3/2+2α < β ≤ γ < 2.
If the bad primes are a positive proportion of all primes up to N,
the proportion goes to zero uniformly at every endpoint M in
[N^β, N^γ]. This statement puts no restriction on how often the
first proportion may be positive.
-/

noncomputable section
namespace A211384BoxPacking
open Finset Filter Topology A211384BoxUpper

theorem subset {H : ℕ → ℕ} {M N : ℕ} (h : M ≤ N) :
    lowSet H M ⊆ lowSet H N := by
  intro q hq
  exact mem_lowSet.mpr ⟨(mem_lowSet.mp hq).1.trans h,(mem_lowSet.mp hq).2⟩

theorem large_index {H : ℕ → ℕ} {γ ε : ℝ} (hγ : γ < 2) (hε : 0 < ε) (B : ℕ) :
    ∀ᶠ N : ℕ in atTop, ε * N.primeCounting ≤ ((lowSet H N).card:ℝ) →
      ∃ p : ℕ, B ≤ p ∧ Low (H p) p ∧ p ≤ N ∧ (N:ℝ)^γ < (p:ℝ)^2 := by
  have ht := (tendsto_natCast_atTop_atTop (R:=ℝ)).comp Nat.tendsto_primeCounting
  filter_upwards [subpower (by linarith : γ/2 < 1) hε,
    ht.eventually (eventually_gt_atTop ((B:ℝ)/ε)),eventually_gt_atTop 0] with N h₁ h₂ h₃
  intro hN
  have h₄ := (div_lt_iff₀ hε).mp h₂
  rw [mul_comm _ ε] at h₄
  have hB : B < (lowSet H N).card := by exact_mod_cast h₄.trans_le hN
  have hn : (lowSet H N).Nonempty := card_pos.mp (by omega)
  let p := (lowSet H N).max' hn
  have hp : p ∈ lowSet H N := max'_mem _ hn
  have hp₀ : (lowSet H N).card ≤ p := by
    have ht : lowSet H N ⊆ Ioc 0 p := fun q hq =>
      mem_Ioc.mpr ⟨(mem_lowSet.mp hq).2.1.pos,le_max' _ _ hq⟩
    exact (card_le_card ht).trans (by simp)
  obtain ⟨hpN,hpl⟩ := mem_lowSet.mp hp
  refine ⟨p,by omega,hpl,hpN,?_⟩
  have hp' : (N:ℝ)^(γ/2) < p := by
    have h₅ := (h₁.trans_le hN).trans_le
      (by exact_mod_cast hp₀ : ((lowSet H N).card:ℝ) ≤ p)
    linarith [Real.rpow_pos_of_pos (by positivity : 0 < (N:ℝ)) (γ/2)]
  have := pow_lt_pow_left₀ hp' (by positivity) (by decide : 2 ≠ 0)
  rwa [← Real.rpow_mul_natCast (by positivity),Nat.cast_ofNat,div_mul_cancel₀ _ (by norm_num)] at this

theorem separated {H : ℕ → ℕ} (hm : Monotone H) (h₁ : ∀ q : ℕ, 0 < q → 0 < H q)
    {α β γ ε : ℝ} (hα : 0 ≤ α) (hβ : 3/2 + 2*α < β) (hβγ : β ≤ γ) (hγ : γ < 2)
    (hg : ∀ᶠ q : ℕ in atTop, (H q:ℝ) ≤ (q:ℝ)^α) (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, ∀ M : ℕ, (N:ℝ)^β ≤ M → (M:ℝ) ≤ (N:ℝ)^γ →
      ((lowSet H N).card:ℝ) < ε * N.primeCounting ∨
      ((lowSet H M).card:ℝ) < ε * M.primeCounting := by
  have hle : ∀ᶠ q : ℕ in atTop, H q ≤ q := by
    filter_upwards [hg,eventually_ge_atTop 1] with q hq hq₀
    have hq' := hq.trans (Real.rpow_le_rpow_of_exponent_le
      (by exact_mod_cast hq₀ : (1:ℝ) ≤ q) (by linarith : α ≤ 1))
    rw [Real.rpow_one] at hq'
    exact_mod_cast hq'
  obtain ⟨B,hB⟩ := eventually_atTop.mp (count_power hm h₁ hle)
  have hβ₀ : 0 < β := by linarith
  let δ := (3/2+2*α)/β
  have hδ₀ : 0 ≤ δ := by unfold δ; positivity
  have hδ₁ : δ < 1 := (div_lt_one hβ₀).mpr hβ
  obtain ⟨C,hC⟩ := eventually_atTop.mp (subpower hδ₁ hε)
  have ht := tendsto_pow_atTop (by decide : 2 ≠ 0) (α:=ℕ)
  filter_upwards [large_index (H:=H) hγ hε B,ht.eventually hg,eventually_ge_atTop C,
    eventually_ge_atTop 1] with N hN hg' hNC hN₁
  intro M hM hM'
  by_cases h : ((lowSet H N).card:ℝ) < ε * N.primeCounting
  · exact .inl h
  right
  obtain ⟨p,hp,hpl,hpN,hp₂⟩ := hN (le_of_not_gt h)
  have hp₀ : M ≤ p^2 := by exact_mod_cast (hM'.trans hp₂.le)
  have hn : (1:ℝ) ≤ N := by exact_mod_cast hN₁
  have hNM : N ≤ M := by
    have h := Real.rpow_le_rpow_of_exponent_le hn (by linarith : 1 ≤ β)
    rw [Real.rpow_one] at h
    exact_mod_cast h.trans hM
  have hδ : ((N:ℝ)^2)^α * w N ≤ (M:ℝ)^δ := by
    apply le_trans _ (Real.rpow_le_rpow (by positivity) hM hδ₀)
    rw [← Real.rpow_mul (by positivity),show β*δ = 3/2 + 2*α by unfold δ; field_simp,
      ← Real.rpow_natCast_mul (by positivity),Nat.cast_ofNat,Real.rpow_add (by positivity),w,mul_comm]
  rw [Nat.cast_pow] at hg'
  have hH : (H (p^2):ℝ) ≤ ((N:ℝ)^2)^α :=
    (by exact_mod_cast hm (Nat.pow_le_pow_left hpN 2) : (H (p^2):ℝ) ≤ H (N^2)).trans hg'
  apply lt_of_le_of_lt _ (hC M (hNC.trans hNM))
  apply le_trans (by exact_mod_cast card_le_card (subset (H:=H) hp₀) :
    ((lowSet H M).card:ℝ) ≤ (lowSet H (p^2)).card)
  apply (hB p hp hpl).trans
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  exact (mul_le_mul hH (wm hpN) (by unfold w; positivity) (by positivity)).trans hδ

end A211384BoxPacking
