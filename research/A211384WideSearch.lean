import A211384WideScale
import Mathlib.Data.Nat.Factorization.Basic

/-!
# A rough number in any sufficiently long interval

The lower bound is explicit and uniform in the location of the interval.
-/

namespace A211384Wide.Sieve
open Finset
set_option maxHeartbeats 2200000
set_option exponentiation.threshold 1500

theorem cut_below {w : ℕ} (hw : 2^145≤w) :
    ∃ n, cut n ^145≤w ∧ w<cut n ^290 := by
  have h₀ : ∃ n, w<cut n ^145 :=
    ⟨w,lt_of_lt_of_le (by have := cut_ge w;omega : w<cut w) (Nat.le_self_pow (by decide) _)⟩
  let k := Nat.find h₀
  have h₁ : w<cut k ^145 := Nat.find_spec h₀
  have h₂ : 0<k := by
    by_contra! hk
    rw [Nat.eq_zero_of_le_zero hk,cut] at h₁
    omega
  refine ⟨k-1,le_of_not_gt (Nat.find_min h₀ (show k-1<k by omega)),?_⟩
  rw [show k=k-1+1 by omega,cut,←pow_mul] at h₁
  exact h₁

theorem rough_interval {w : ℕ} (hw : 2^145≤w) (i : ℕ) :
    ∃ t, i<t ∧ t≤ i+w ∧ ∀ q∈t.primeFactors, w<q^290 := by
  obtain ⟨n,h₀,h₁⟩ := cut_below hw
  have h₂ := survivors h₀ i
  unfold count at h₂
  obtain ⟨t,ht⟩ := Finset.card_pos.mp (Nat.cast_pos.mp h₂)
  obtain ⟨h₃,_,h₄⟩ := mem_filter.mp ht
  obtain ⟨h₅,h₆⟩ := mem_Ioc.mp h₃
  refine ⟨t,h₅,h₆,fun q hq => h₁.trans_le (Nat.pow_le_pow_left ?_ _)⟩
  obtain ⟨hp,hd,_⟩ := Nat.mem_primeFactors.mp hq
  by_contra! h
  exact h₄ q (mem_filter.mpr ⟨mem_Ioc.mpr ⟨hp.one_lt,h.le⟩,hp⟩) hd

theorem rough_card {w t D : ℕ} (hw : 2^145≤w) (ht : 0<t)
    (hl : t^290≤w^D) (h : ∀ q ∈ t.primeFactors, w<q^290) :
    t.primeFactors.card≤D := by
  have h₀ : 1<w := lt_of_lt_of_le (by decide) hw
  have h₁ : w^(t.primeFactors.card)≤t^290 := by
    calc
      _ = ∏ _ ∈ t.primeFactors, w := by simp
      _ ≤ ∏ q ∈ t.primeFactors, q^290 :=
        prod_le_prod (fun q hq => (h q hq).le)
      _ = (∏ q ∈ t.primeFactors, q)^290 := by rw [prod_pow]
      _ ≤ _ := Nat.pow_le_pow_left (Nat.le_of_dvd ht (Nat.prod_primeFactors_dvd t)) _
  exact (Nat.pow_le_pow_iff_right h₀).mp (h₁.trans hl)

#print axioms rough_interval
#print axioms rough_card
end A211384Wide.Sieve
