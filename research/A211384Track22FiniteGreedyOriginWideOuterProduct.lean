import A211384Track22FiniteGreedyOriginWideOuterMain

/-!
# Full column discrepancy with no logarithmic loss
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

variable {L : Finset Nat}

theorem Peak.origin_outer_sheet (h : Peak p p z) (L : Finset Nat) :
    a z*(∏ d∈originOuterSheet (p*p*z) (p*z) L,multiplier d)<
      originDebtQ p (p*z)*a (p*z) := by
  have hp := h.pair.left.large
  have hz := h.base
  have h₁ : p*z∣p*p*z := by rw [Nat.mul_assoc];exact Nat.dvd_mul_left ..
  have h₂ := origin_outer_sheet_bound (by positivity : 0<p*p*z) h₁ L
  have h₃ : residual (a (p*p*z)) (a (p*z))∣Q p (p*z) := by
    rw [residual_spec (positive (by positivity)),quot,Nat.mul_assoc p p]
  have h₄ := Nat.le_of_dvd (q_pos (by omega : 0<p) (by positivity : 0<p*z)) h₃
  have h₅ := origin_debt_q_pos (by omega : 0<p) (by positivity : 0<p*z)
  have h₆ := Nat.mul_lt_mul_of_pos_right h.loss (positive (by omega : 0<z))
  rw [quot,Nat.mul_comm] at h₆
  apply lt_of_le_of_lt _ (Nat.mul_lt_mul_of_pos_left h₆ h₅)
  rw [Nat.mul_left_comm (originDebtQ ..),originDebtQ,←Nat.mul_assoc p p]
  exact Nat.mul_le_mul_left _ (le_trans h₂ (Nat.mul_le_mul_left _ h₄))

theorem OriginManyRows.column (o : OriginManyRows p z i L) (h : Peak p p z)
    (hz : 27≤z) (hs : (test p p z).oneSided (a (z-1)+2))
    (hf : (test p p z).fits (a (z-1)+2)) (hh : a (z-1)<2*(slots p p z+1))
    (hi : L.card*L.card+1≤ i) (hl : 4≤L.card)
    (hu : ∀ r∈L,a (Nat.gcd r (p*z))^2≤a (p*z)*a (z-1)) :
    a z^4*a (p*z)^(L.card-4)*a (z-1)^((2*(i-L.card*L.card)-1)*L.card)<
      originDebtQ p (p*z)^4 := by
  have h₁ := o.main h hz hs hf hh hi hu
  rw [Nat.mul_pow,←Nat.pow_mul] at h₁
  have h₂ := Nat.pow_lt_pow_left (h.origin_outer_sheet L) (by decide : 4≠0)
  rw [Nat.mul_pow,Nat.mul_pow] at h₂
  apply Nat.lt_of_mul_lt_mul_right (a:=a (p*z)^4)
  apply lt_of_le_of_lt _ h₂
  apply le_trans _ (Nat.mul_le_mul_left _ h₁)
  rw [Nat.mul_right_comm, Nat.mul_assoc (a z^4),←Nat.pow_add,Nat.sub_add_cancel hl]
  exact le_of_eq (by ring)

end A211384Rounding
#print axioms A211384Rounding.Peak.origin_outer_sheet
#print axioms A211384Rounding.OriginManyRows.column
