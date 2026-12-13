import A211384WideTripleScale

/-!
# Simultaneous roughness around a multiple of six
-/

namespace A211384Wide.Triple
open Finset
open Sieve (cut cut_ge cut_two)
set_option maxHeartbeats 2200000
set_option exponentiation.threshold 5000

theorem cut_below {w : ℕ} (hw : 4^663≤w) :
    ∃ n, cut (n+1) ^663≤w ∧ w<cut (n+1) ^1326 := by
  have h₀ : ∃ n, w<cut (n+1) ^663 :=
    ⟨w,lt_of_lt_of_le (by have := cut_ge (w+1);omega : w<cut (w+1))
      (Nat.le_self_pow (by decide) _)⟩
  let k := Nat.find h₀
  have h₁ : w<cut (k+1) ^663 := Nat.find_spec h₀
  have h₂ : 0<k := by
    by_contra! hk
    rw [Nat.eq_zero_of_le_zero hk,show cut (0+1)=4 by rfl] at h₁
    omega
  refine ⟨k-1,le_of_not_gt (Nat.find_min h₀ (show k-1<k by omega)),?_⟩
  rw [Nat.sub_add_cancel h₂]
  rw [Sieve.cut,←pow_mul] at h₁
  exact h₁

private theorem avoids_small {u q : ℕ} (hu : u%6=1) (hq : q.Prime) (hs : q<5) :
    ¬ q∣u ∧ ¬ q∣6*u-1 ∧ ¬q∣6*u+1 := by
  have hp := hq.two_le
  have h : q≤3 := by
    by_contra! h
    rw [show q=4 by omega] at hq
    exact (by decide : ¬Nat.Prime 4) hq
  have ht : q=2 ∨ q=3 := by omega
  rcases ht with rfl|rfl <;> omega

private theorem avoids_large {u q : ℕ} (hu : 0<u) (hq : 5≤q) (hc : clean q (6*u)) :
    ¬ q∣u ∧ ¬ q∣6*u-1 ∧ ¬q∣6*u+1 := by
  refine ⟨fun h => hc.1 (dvd_mul_of_dvd_right h 6).modEq_zero_nat, fun h => hc.2.1 ?_,
    fun h => hc.2.2 ?_⟩
  · exact ((Nat.modEq_iff_dvd' (show 1≤6*u by omega)).mpr h).symm
  apply Nat.ModEq.add_right_cancel' 1
  rw [Nat.sub_add_cancel (by omega : 1≤q)]
  exact h.modEq_zero_nat.trans (dvd_refl q).zero_modEq_nat

theorem rough_triple {w : ℕ} (hw : 4^663≤w) (i : ℕ) :
    ∃ u : ℕ, i<6*u ∧ 6*u≤ i+w ∧ ∀ q : ℕ, Nat.Prime q → q^1326≤w →
      ¬ q∣u ∧ ¬ q∣6*u-1 ∧ ¬q∣6*u+1 := by
  obtain ⟨n,h₀,h₁⟩ := cut_below hw
  have h₂ := survivors h₀ i
  unfold count at h₂
  obtain ⟨t,ht⟩ := Finset.card_pos.mp (Nat.cast_pos.mp h₂)
  obtain ⟨h₃,h₄,h₅⟩ := mem_filter.mp ht
  obtain ⟨h₆,h₇⟩ := mem_Ioc.mp h₃
  have h₈ : t%36=6 := h₄
  let u := t/6
  have h₉ : t=6*u := by unfold u;omega
  have hu : u%6=1 := by unfold u;omega
  rw [h₉] at h₅ h₆ h₇
  refine ⟨u,h₆,h₇,fun q hq hq' => ?_⟩
  by_cases hs : q<5
  · exact avoids_small hu hq hs
  have hl : q≤cut (n+1) := by
    by_contra! h
    exact h₁.not_ge ((Nat.pow_le_pow_left h.le _).trans hq')
  exact avoids_large (by omega) (by omega) (h₅ q (mem_filter.mpr
    ⟨mem_Ioc.mpr ⟨by omega,hl⟩,hq⟩))

#print axioms rough_triple
end A211384Wide.Triple
