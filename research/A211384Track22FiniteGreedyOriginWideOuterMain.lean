import A211384Track22FiniteGreedyOriginWideOuterFill

/-!
# Unconditional fourth-power pressure against the upper column
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

variable {L : Finset Nat}

theorem OriginManyRows.main (o : OriginManyRows p z i L) (h : Peak p p z)
    (hz : 27≤z) (hs : (test p p z).oneSided (a (z-1)+2))
    (hf : (test p p z).fits (a (z-1)+2)) (hh : a (z-1)<2*(slots p p z+1))
    (hi : L.card*L.card+1≤ i)
    (hu : ∀ r∈L,a (Nat.gcd r (p*z))^2≤a (p*z)*a (z-1)) :
    (a (p*z)*a (z-1)^(2*(i-L.card*L.card)-1))^L.card≤
      (∏ d∈originOuterSheet (p*p*z) (p*z) L,multiplier d)^4 := by
  let S := originOuterSheet (p*p*z) (p*z) L
  have hp := h.pair.left.large
  have hv : 0<p*p*z := by positivity
  have hd : ∀ d∈S,0<multiplier d := fun _ h=>origin_outer_sheet_pos hv h
  have h₁ := origin_outer_column_bound (L:=L) (fun _ h=>origin_outer_sheet_few h) hd
  have h₂ := Nat.pow_le_pow_left h₁ 2
  rw [←Finset.prod_pow,←Nat.pow_mul] at h₂
  apply le_trans _ h₂
  rw [←Finset.prod_const]
  apply Finset.prod_le_prod'
  intro r hr
  exact o.pressure h hz hs hf hh hi hr (hu _ hr)
    (Finset.prod_pos fun _ h=>hd _ (Finset.mem_filter.mp h).1) (o.sheet hr _)

theorem origin_outer_sheet_bound (hn : 0<n) (hd : x∣n) (L : Finset Nat) :
    (∏ d∈originOuterSheet n x L,multiplier d)≤
      originDebt n/originDebt x*residual (a n) (a x) := by
  rw [origin_debt_jump hn hd]
  apply Nat.le_of_dvd
  · exact Finset.prod_pos fun _ h=>mul_pos_of_step (Nat.pos_of_dvd_of_pos
      (Nat.mem_divisors.mp (Finset.mem_sdiff.mp h).1).1 hn)
  apply Finset.prod_dvd_prod_of_subset
  intro d hv
  obtain ⟨hh,hu⟩ := Finset.mem_sdiff.mp (Finset.mem_filter.mp hv).1
  exact Finset.mem_sdiff.mpr ⟨Nat.mem_divisors.mpr
    ⟨(Nat.mem_properDivisors.mp hh).1,hn.ne'⟩,hu⟩

end A211384Rounding
#print axioms A211384Rounding.OriginManyRows.main
#print axioms A211384Rounding.origin_outer_sheet_bound
