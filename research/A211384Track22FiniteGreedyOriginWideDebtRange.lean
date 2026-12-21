import A211384Track22FiniteGreedyOriginWideDebtProduct

/-!
# Summing the common factors from one to k in the exact discrepancy
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

variable {K : Finset Nat}

def originLineWeight (i k : Nat) :=
  ∑ m∈Finset.range k,(i-16*((m+1)*(m+1)))

theorem Peak.origin_line_total (h : Peak p p z) (hz : 27≤z)
    (hs : (test p p z).oneSided (a (z-1)+2)) (hf : (test p p z).fits (a (z-1)+2))
    (hh : a (z-1)<2*(slots p p z+1)) (ho : OriginManyDeletes p z K)
    (hk : 0<k) (hl : 4*k≤K.card) (hi : 16*(k*k)≤ i) (ha : 24*(i*i)≤p) :
    a (z-1)^originLineWeight i k<originDebt (p*p*z)^((p*p*z).log2+1) := by
  have hp := h.pair.left.large
  have hv : 0<p*p*z := by positivity
  have hy := positive (by omega : 0<z-1)
  have h₁ := Nat.le_of_dvd (origin_debt_pos hv) (origin_line_budget hv (Finset.range k))
  apply lt_of_lt_of_le _ (Nat.pow_le_pow_left h₁ _)
  rw [originLineWeight,←Finset.prod_pow_eq_pow_sum,←Finset.prod_pow]
  refine Finset.prod_lt_prod_of_nonempty (fun _ _=>Nat.pow_pos hy) ?_
    (Finset.card_pos.mp (by rwa [Finset.card_range]))
  intro m hm
  have hm' := Finset.mem_range.mp hm
  exact h.origin_many_share hz hs hf hh ho (by omega) (by omega)
    (le_trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul hm' hm')) hi) ha

theorem origin_line_numerical (hi : 16*(k*k)≤ i) :
    3*originLineWeight i k+8*k*(k+1)*(2*k+1)=3*k*i := by
  induction k with
  | zero => simp [originLineWeight]
  | succ k ih =>
    have h₁ := ih (le_trans (Nat.mul_le_mul_left _
      (Nat.mul_le_mul (Nat.le_succ _) (Nat.le_succ _))) hi)
    rw [originLineWeight,Finset.sum_range_succ]
    rw [originLineWeight] at h₁
    have h₂ := Nat.sub_add_cancel hi
    nlinarith only [h₁,h₂]

end A211384Rounding
#print axioms A211384Rounding.Peak.origin_line_total
#print axioms A211384Rounding.origin_line_numerical
