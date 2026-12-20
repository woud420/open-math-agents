import A211384Track22FiniteSpanRisePolynomial

/-!
# One more prime factor allowed in the individual deletion test
-/
namespace A211384Rounding

variable {p q r s t x y n d f k m u v w : Nat}

variable {z b : Nat}

theorem span_rise_full_cost (hq : 0<q) (hz : 196≤z)
    (hc : (rungFront q z 1).card≤2*k+2)
    (hm : ∀ r∈rungFront q z 1,14*spanRisePart q z r≤a (Nat.sqrt z)) :
    14*12^k*spanRiseLCM q z≤a (Nat.sqrt z)^(2*k+2) := by
  let e := rungFront q z 1
  let F := spanRisePart q z
  have hh : ∀ r∈e, 0<F r := by
    intro r hr
    exact Nat.pos_of_dvd_of_pos (residual_dvd ..)
      (positive (Nat.mul_pos hq (tie_mass_div (Finset.mem_filter.mp hr).1).1))
  have hl : spanRiseLCM q z≤∏ r∈e,F r :=
    Nat.le_of_dvd (Finset.prod_pos hh)
      (Finset.lcm_dvd fun r hr=>Finset.dvd_prod_of_mem F hr)
  let B := a (Nat.sqrt z)/14
  have hp : 1≤B := by
    have := Nat.le_trans (Nat.le_sqrt.mpr (by omega : 14*14≤z))
      (above (by have := Nat.le_sqrt.mpr (by omega : 14*14≤z); omega)).le
    unfold B
    omega
  have hv : (∏ r∈e,F r) ≤ B^e.card := by
    rw [←Finset.prod_const]
    exact Finset.prod_le_prod' (fun r hr=>by have := hm r hr; unfold F B;omega)
  have hb := Nat.le_trans hl (Nat.le_trans hv (Nat.pow_le_pow_right hp hc))
  exact Nat.le_trans (Nat.mul_le_mul (show 14*12^k≤14^(2*k+2) from by
    rw [Nat.pow_add,Nat.pow_mul,Nat.mul_comm];exact Nat.mul_le_mul (Nat.pow_le_pow_left (by decide) _) (by decide)) hb) (by
    rw [←Nat.mul_pow]
    exact Nat.pow_le_pow_left (Nat.mul_div_le _ _) _)


theorem Peak.span_rise_full (h : Peak 2 q z) (hz : 27≤z)
    (hs : (test 2 q z).oneSided (a (z-1)+2))
    (hf : (test 2 q z).fits (a (z-1)+2))
    (hh : a (z-1)<2*(slots 2 q z+1))
    (hd : Q 2 z*a (z-1)<6*Q 2 (z-1)) (hq : 4*2^k≤q+1)
    (ht : z.primeFactors.card≤2*k+2) (hz' : 196≤z) :
    ∃ r∈z.primeFactors,r<q ∧ a (Nat.sqrt z)<14*spanRisePart q z r := by
  have hp := h.pair.right.large
  have hs₀ : rungFront q z 1⊆z.primeFactors := Finset.filter_subset _ _
  have hc := Nat.le_trans (Finset.card_le_card hs₀) ht
  by_contra! he
  have h₁ : ∀ r∈rungFront q z 1,14*spanRisePart q z r≤a (Nat.sqrt z) := by
    intro r hr
    obtain ⟨hr,hv,hn⟩ := Finset.mem_filter.mp hr
    rw [Nat.pow_one] at hv
    exact he r hr (by omega)
  by_cases hh₁ : (rungFront q z 1).card≤2*k+1
  · have hl := span_rise_single_cost (by omega : 0<q) hz' hh₁ h₁
    have hm : RungPack z q 1 (2*k+2) := by
      apply h.span_rise_strong (m:=2*k+1) hz hs hf hh hd hq (by decide)
        ((span_rise_lcm_spec (by omega)).mp (Nat.dvd_refl _)) (span_rise_lcm_pos (by omega))
      rw [Nat.pow_one,Nat.mul_one,show 2*k+1+1=2*(k+1) by omega,Nat.mul_comm]
      exact Nat.mul_le_mul_left _ hl
    have hv := (A211384Rounding.span_grid_density (by omega) hp hm).2
    omega
  have hl := span_rise_full_cost (by omega : 0<q) hz' hc h₁
  have he' := Finset.eq_of_subset_of_card_le hs₀ (by omega)
  have hu : rungRest q z 1=∅ := by
    ext r
    simp only [rungRest,Finset.mem_filter,Finset.notMem_empty,iff_false]
    rintro ⟨hr,hr'⟩
    rw [←he'] at hr
    exact Nat.not_le_of_gt hr' (Finset.mem_filter.mp hr).2.1
  have ha := (h.step_resets (by omega) (by omega) hs hf).2.2
  have hb := rung_rest_quot h.pair.right (by omega) ha
    ((span_rise_lcm_spec (by omega)).mp (Nat.dvd_refl _))
  rw [hu,Finset.prod_empty,Nat.mul_one] at hb
  have hv := Nat.le_of_dvd (span_rise_lcm_pos (by omega)) hb
  have hs' := h.span_rise_floor hz hs hf hh hd hq
  rw [show 2*(k+1)=2*k+2 by omega] at hs'
  have hs'' : Nat.sqrt z≤z-1 := by have := Nat.sqrt_lt_self (by omega : 1<z);omega
  exact Nat.not_lt_of_ge (Nat.le_trans (Nat.mul_le_mul_left _ hv) (Nat.le_trans hl
    (Nat.pow_le_pow_left (term_mono hs'') _))) hs'

end A211384Rounding
#print axioms A211384Rounding.span_rise_full_cost
#print axioms A211384Rounding.Peak.span_rise_full
