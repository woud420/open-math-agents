import A211384WidePrimeAlternatives
import A211384BoxStrict

/-!
# Quantitatively many prime crossings in a fixed band

Mass in an arc can be bounded from below by tracking the surplus
in the Fejér test. This yields a positive proportion in the
logarithmically weighted prime set for any fixed band and arc.
-/

namespace A211384Wide
open A211384Box Filter Finset Topology
set_option maxHeartbeats 2000000

noncomputable def inBand (b c l u : ℝ) (p : ℕ) :=
  (primes b c p).filter fun q => l<frac p q ∧ frac p q<u

theorem kernel_cap (N : ℕ) (x : ℝ) : kernel N x≤(N:ℝ)^2 := by
  apply pow_le_pow_left₀ (norm_nonneg _) _ 2
  apply (norm_sum_le ..).trans
  simp [norm_pow,norm_E]

theorem band_weight {b c l a u : ℝ} (hb : 0 < b) (hc : b < c)
    (hl : 0 < l) (ha : l < a) (hu : a < u) (hu' : u < 1) :
    ∃ δ : ℝ, 0<δ ∧ ∀ᶠ p : ℕ in atTop,
        δ≤∑ t∈inBand b c l u p, A211384Box.weight p t := by
  obtain ⟨d,hd,hbound⟩ := off_arc hl ha hu hu'
  obtain ⟨N,hN⟩ := exists_nat_gt ((2/d)^2)
  have hN' : 0<(N:ℝ) := lt_trans (by positivity) hN
  have h₀ := (kernelSum_limit A211384Vaughan.prime_cancellation hb hc a N).sub
    ((mass hb hc).const_mul ((2/d)^2))
  let δ := ((N:ℝ)*(c-b)-(2/d)^2*(c-b))/2
  have hδ : 0<δ := div_pos (sub_pos.mpr (mul_lt_mul_of_pos_right hN (sub_pos.mpr hc)))
    (by norm_num)
  refine ⟨δ/(N:ℝ)^2,by positivity,?_⟩
  have h₁ : δ<(N:ℝ)*(c-b)-(2/d)^2*(c-b) := by unfold δ at *;linarith
  filter_upwards [h₀.eventually (lt_mem_nhds h₁)] with p hp
  change δ < kernelSum b c a N p - (2/d)^2*(∑ t∈primes b c p, A211384Box.weight p t) at hp
  rw [div_le_iff₀ (by positivity)]
  apply hp.le.trans
  unfold inBand kernelSum
  rw [sum_filter,mul_sum,←sum_sub_distrib,sum_mul]
  apply sum_le_sum
  intro t ht
  have ht' := (prime_mem hb ht).1
  have hpos : (0 : ℝ) < t := by exact_mod_cast ht'.pos
  have hw : 0 ≤ A211384Box.weight p t :=
    div_nonneg (Real.log_nonneg (by exact_mod_cast ht'.one_le)) (Nat.cast_nonneg p)
  by_cases h : l<frac p t ∧ frac p t<u
  · rw [ite_eq_left h]
    exact (sub_le_self _ (mul_nonneg (sq_nonneg _) hw)).trans
      (mul_le_mul_of_nonneg_left (kernel_cap _ _) hw)
  have hfrac : frac p t ∈ Set.Icc (0:ℝ) 1 := by
    unfold frac
    exact ⟨by positivity, le_of_lt ((div_lt_one hpos).mpr
      (by exact_mod_cast Nat.mod_lt (p^2) ht'.pos))⟩
  rw [ite_eq_right h,zero_mul,sub_nonpos,mul_comm ((2/d)^2)]
  exact mul_le_mul_of_nonneg_left (tail_bound hd (hbound _ hfrac h) N) hw

#print axioms band_weight
end A211384Wide
