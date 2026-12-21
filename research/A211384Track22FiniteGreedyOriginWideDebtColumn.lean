import A211384Track22FiniteGreedyOriginWideDebtUpper

/-!
# Amplified discrepancy confined to the upper prime column
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

variable {K : Finset Nat}

theorem Peak.origin_outer_column (h : Peak p p z) (hz : 27≤z)
    (hs : (test p p z).oneSided (a (z-1)+2)) (hf : (test p p z).fits (a (z-1)+2))
    (hh : a (z-1)<2*(slots p p z+1))
    (he : ∀ r∈K,∀ s∈K,r≠s → Nat.Coprime r s)
    (hr : ∀ r∈K,1<r ∧ 3*r≤p ∧ r∣z ∧ p*p<r^3)
    (hk : 0<k) (hl : 8*k≤K.card) (hi : 64*(k*k)+1≤ i) (ha : 24*(i*i)≤p) :
    a (z-1)^(∑ j∈Finset.range k,(i-(64*((j+1)*(j+1))+1)))<
      originDebtQ p (p*z)^((p*p*z).log2+1) := by
  have hp := h.pair.left.large
  have hv : 0<p*p*z := by positivity
  have hy := positive (by omega : 0<z-1)
  have h₁ := Nat.le_of_dvd (origin_debt_q_pos (by omega : 0<p) (by positivity : 0<p*z))
    (show (∏ j∈Finset.range k,originOuterShare (p*p*z) (p*z) (j+1))∣originDebtQ p (p*z) from
      by
        rw [originDebtQ,←Nat.mul_assoc p p]
        exact origin_outer_budget hv (by rw [Nat.mul_assoc];exact Nat.dvd_mul_left ..) _)
  let w := fun j=>i-(64*((j+1)*(j+1))+1)
  have h₂ : a (z-1)^(∑ j∈Finset.range k,w j)<originDebtQ p (p*z)^((p*p*z).log2+1) := by
    apply lt_of_lt_of_le _ (Nat.pow_le_pow_left h₁ _)
    rw [←Finset.prod_pow_eq_pow_sum,←Finset.prod_pow]
    refine Finset.prod_lt_prod_of_nonempty (fun _ _=>Nat.pow_pos hy) ?_
      (Finset.card_pos.mp (by rwa [Finset.card_range]))
    intro m hm
    have hm' := Finset.mem_range.mp hm
    exact h.origin_outer_total hz hs hf hh he hr (by omega) (by omega)
      (le_trans (Nat.add_le_add_right (Nat.mul_le_mul_left _ (Nat.mul_le_mul hm' hm')) _) hi) ha
  exact h₂

end A211384Rounding
#print axioms A211384Rounding.Peak.origin_outer_column
