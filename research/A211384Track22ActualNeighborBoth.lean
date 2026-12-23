import A211384Track22ActualNeighborRepeat

/-!
# A remainder constraint at every recovered quotient level
-/

namespace A211384Rounding.LastFall

variable {n p q z x y i j u v t b d c k l r s w : ℕ}

theorem recovery_row (h : Peak p q z) (hx : 2 ≤ x) (hy : x+2*z ≤ q*z)
    (hl : Q p x ≤ b) (hb : b < Q p z) (he : ¬Earlier (p*q*z)) :
    ∃ w, 0 < w ∧ w < 2*z ∧ Q p (x+w-1) ≤ b ∧ b < Q p (x+w) ∧
      (a x ≤ Q p (x+w)*(a (x+w)-a x) ∨
       (a (p*(x+w-1))/a x ≤ b ∧ b < a (p*(x+w))/a x ∧
        accumulated (rowMinimum (p*q*z) p x) x w ≤ a (p*(x+w))%a x)) := by
  have hp := h.pair.left.large
  obtain ⟨i,hi,hu,ha,hc⟩ := recover_right h (by omega : 0 < x) hy hl hb
  refine ⟨i-x,by omega,by omega,?_⟩
  rw [Nat.add_sub_of_le hi.le]
  refine ⟨ha,hc,?_⟩
  rcases le_or_gt (a x) (Q p i*(a i-a x)) with ht|ht
  · exact .inl ht
  have hv := short_row_budget (by omega : 0 < p) (by omega : 0 < x)
    (w:=i-x) (by rwa [Nat.add_sub_of_le hi.le]) he
  rw [Nat.add_sub_of_le hi.le] at hv
  refine .inr ⟨?_,?_,hv⟩
  · rwa [(recover_short_row (by omega : 0 < p) (by omega : 0 < x)
      (by omega : x ≤ i-1) (by omega : i-1 ≤ i) ht).1]
  rwa [(recover_short_row (by omega : 0 < p) (by omega : 0 < x)
    hi.le le_rfl ht).1]

theorem short_crossing_exact (hp : 0 < p) (hx : 0 < x) (hi : x < i)
    (ha : Q p (i-1) ≤ b) (hc : b < Q p i)
    (ht : Q p i*(a i-a x) < a x) :
    a (p*(i-1)) < (b+1)*a x ∧ (b+1)*a x ≤ a (p*i) := by
  have hl := (recover_short_row hp hx (by omega : x ≤ i-1) (by omega : i-1 ≤ i) ht).1
  have hu := (recover_short_row hp hx hi.le le_rfl ht).1
  exact ⟨(Nat.div_lt_iff_lt_mul (positive hx)).mp (by omega),
    (Nat.le_div_iff_mul_le (positive hx)).mp (by omega)⟩

end A211384Rounding.LastFall

#print axioms A211384Rounding.LastFall.recovery_row
#print axioms A211384Rounding.LastFall.short_crossing_exact
