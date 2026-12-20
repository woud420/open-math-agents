import A211384Track22FiniteSpanGridFour

/-!
# Dyadic spending with levels selected by a divisor
-/
namespace A211384Rounding

variable {p q r s t x y n d f k m u v w : Nat}

variable {i j : Nat}

def spanNarrow (p x y : Nat) :=
  ∏ r∈y.primeFactors,∏ j∈Finset.range (spanLadder y r),spanEntry p x r j

theorem span_narrow_levels (hx : 0<x) (hy : y∣x) (hr : r∈y.primeFactors)
    (hj : j<spanLadder y r) :
    r∈x.primeFactors ∧ j<spanLadder x r := by
  refine ⟨Nat.primeFactors_mono hy hx.ne' hr,Nat.lt_of_lt_of_le hj ?_⟩
  rw [spanLadder,spanLadder,Nat.log2_eq_log_two,Nat.log2_eq_log_two]
  exact Nat.succ_le_succ (Nat.log_mono_right (Nat.factorization_le_iff_dvd
    (Nat.pos_of_dvd_of_pos hy hx).ne' hx.ne' |>.mpr hy r))

theorem span_narrow_pos (hp : 0<p) (hx : 0<x) (hy : y∣x) : 0<spanNarrow p x y := by
  apply Finset.prod_pos
  intro r hr
  apply Finset.prod_pos
  intro j hj
  obtain ⟨hr,hj⟩ := span_narrow_levels hx hy hr (Finset.mem_range.mp hj)
  exact span_entry_pos hp hx hr hj

theorem Prior.span_narrow (h : Prior n) (hp : IsPrime p) (hx : 0<x)
    (hy : y∣x) (hs : SmallFour (p*x)) (hn : x≤n) :
    spanNarrow p x y ≤ a (x-1)^spanLength y := by
  rw [spanNarrow,spanLength,←Finset.prod_pow_eq_pow_sum]
  apply Finset.prod_le_prod'
  intro r hr
  have he : a (x-1)^spanLadder y r=∏ _∈Finset.range (spanLadder y r),a (x-1) := by
    rw [Finset.prod_const,Finset.card_range]
  rw [he]
  apply Finset.prod_le_prod'
  intro j hj
  obtain ⟨hr,hj⟩ := span_narrow_levels hx hy hr (Finset.mem_range.mp hj)
  have hi := span_level_proper hp hs hr hj
  have hd := span_level_dvd hr hj
  apply h.span_repeat_strict hp hi _ hn
  apply Nat.le_trans (Nat.mul_le_mul_right _ (span_level_steps hp.large hr))
  rw [Nat.mul_div_cancel' hd]

theorem span_narrow_steps (hp : 0<p) (hx : 0<x) (hy : y∣x)
    (hi : i∣x) (hd : d∣y) (hg : d∣x/i) :
    tieAt p x i^spanStairs p y (y/d)∣spanNarrow p x y := by
  rw [spanStairs,←Finset.prod_pow_eq_pow_sum]
  apply Finset.prod_dvd_prod_of_dvd
  intro r hr
  rw [spanRung,Nat.div_div_self hd (Nat.pos_of_dvd_of_pos hy hx).ne']
  split
  · rw [Nat.pow_zero];exact Nat.one_dvd _
  rename_i h
  have ht := Nat.pos_of_dvd_of_pos hd (Nat.pos_of_dvd_of_pos hy hx)
  have hm := Nat.log2_self_le h
  have hd' := ((Nat.mem_primeFactors.mp hr).1.pow_dvd_iff_le_factorization ht.ne').mpr hm
  have hl : (d.factorization r).log2<spanLadder y r := by
    rw [spanLadder,Nat.log2_eq_log_two,Nat.log2_eq_log_two]
    exact Nat.lt_succ_of_le (Nat.log_mono_right (Nat.factorization_le_iff_dvd
      ht.ne' (Nat.pos_of_dvd_of_pos hy hx).ne' |>.mpr hd r))
  exact Nat.dvd_trans (span_level_fund (j:=(d.factorization r).log2) hp hx hi
    (Nat.primeFactors_mono hy hx.ne' hr) (Nat.dvd_trans hd' hg))
      (Finset.dvd_prod_of_mem (fun j=>spanEntry p x r j) (Finset.mem_range.mpr hl))

end A211384Rounding
#print axioms A211384Rounding.span_narrow_steps
#print axioms A211384Rounding.Prior.span_narrow
