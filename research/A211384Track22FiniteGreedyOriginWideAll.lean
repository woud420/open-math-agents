import A211384Track22FiniteGreedyOriginWideBoost

/-!
# A multiplicative bound on the complete short-prime family
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem Peak.origin_wide_all (h : Peak p p z) (hz : 27≤z)
    (hs : (test p p z).oneSided (a (z-1)+2)) (hf : (test p p z).fits (a (z-1)+2))
    (hh : a (z-1)<2*(slots p p z+1))
    (he : ¬EightFactors z) (f : Nat → Nat)
    (hu : ∀ i∈z.primeFactors,0<f i ∧ originShortTerm p z i≤a (f i*(z-1))) :
    p+1≤2*(∏ i∈z.primeFactors,f i)+5 := by
  have hv := (h.high_slot (by omega) hs hf hh).1
  have hb := h.equal_cube hz hs hf hh
  rw [←(h.step_resets (by omega) (by omega) hs hf).1] at hb
  obtain ⟨q,r,s,t,u,v,w,o,_,_,hp,_⟩ := h.origin_wide_second hz hs hf hh he
  have h₁ : (∏ i∈z.primeFactors,originShortTerm p z i)≤
      (∏ i∈z.primeFactors,Q (f i) (z-1))*a (z-1)^7 := by
    rw [←o.card,←Finset.prod_const,←Finset.prod_mul_distrib]
    apply Finset.prod_le_prod'
    intro i hi
    rw [quot]
    exact (hu i hi).2
  have h₂ : 36^3≤a z.sqrt^(z.primeFactors.card-2) := by
    have h₀ : 36≤z.sqrt := Nat.le_sqrt.mpr (by omega)
    have := above (by omega : 1<z.sqrt)
    rw [o.card]
    exact le_trans (Nat.pow_le_pow_right (by decide : 0<36) (by decide : 3≤7-2))
      (Nat.pow_le_pow_left (by omega) _)
  by_contra! hl
  have h₃ := h.origin_wide_min (by omega) hp hb f (fun i hi=>(hu i hi).1) (by omega)
  rw [Nat.mul_comm (36^3)] at h₃
  exact Nat.not_le_of_gt h₃ (le_trans (Nat.mul_le_mul_left _ h₂)
    (le_trans (h.origin_sept_lifted hz hs hf hh) h₁))

theorem Peak.origin_wide_all_descent (h : Peak p p z) (hz : 27≤z)
    (hs : (test p p z).oneSided (a (z-1)+2)) (hh : a (z-1)<2*(slots p p z+1))
    (hn : ¬Nat.Prime z) (he : ¬EightFactors z) (f : Nat → Nat)
    (hu : ∀ i∈z.primeFactors,0<f i ∧ (i<p → p*(z/i)≤f i*(z-1)))
    (hl : 2*(∏ i∈z.primeFactors,f i)+5≤p) :
    FailedComposite p p z ∧ Earlier (p*p*z) := by
  apply h.test_descent (by omega) hn
  intro hf
  have hv := h.origin_wide_all hz hs hf hh he f
  apply Nat.not_lt_of_ge hl
  apply hv
  intro i hi
  obtain ⟨hi',h₁⟩ := hu i hi
  refine ⟨hi',?_⟩
  by_cases hc : i<p
  · unfold originShortTerm
    rw [if_neg (by omega)]
    exact term_mono (h₁ hc)
  exact le_trans (origin_short_last hi (by omega)) (term_mono (Nat.le_mul_of_pos_left _ hi'))

end A211384Rounding
#print axioms A211384Rounding.Peak.origin_wide_all
#print axioms A211384Rounding.Peak.origin_wide_all_descent
