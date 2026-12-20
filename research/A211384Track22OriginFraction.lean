import A211384Track22OriginSharpPeak
import A211384Track22OriginForce

/-!
# Reducing the cost of the extra term by a factor of the preceding value
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem Peak.row_fraction (h : Peak p q z) (hz : 27≤z)
    (hs : (test p q z).oneSided (a (z-1)+2))
    (hf : (test p q z).fits (a (z-1)+2))
    (hh : a (z-1)<2*(slots p q z+1)) :
    previousRow p q z*a (z-1)≤a (p*z-1)*a (q*z-1)+3*(Q p (z-1)*Q q (z-1)) := by
  have hp := h.pair.left.large
  have hq := h.pair.right.large
  have ho := h.pair.odd
  have hn := lt_index hp (Nat.mul_pos (by omega : 0<q) (by omega : 0<z))
  rw [←Nat.mul_assoc] at hn
  have hv := lt_index hq (Nat.mul_pos (by omega : 0<p) (by omega : 0<z))
  rw [Nat.mul_left_comm q p,←Nat.mul_assoc] at hv
  have he : a (p*q)*a (z-1)≤Q p (z-1)*Q q (z-1)*3 ∨ RowPaid p q z := by
    by_cases he : p=2
    · subst p; exact .inr (h.row_paid hz)
    by_cases he' : q=2
    · subst q; exact .inr (h.symm.row_paid hz).swap
    left
    have h₁ := Nat.le_trans (joint_double (by omega : 0<p)) (h.before.halving_binary
      h.pair.left (by omega) (by omega : 26≤z-1) (Nat.lt_of_le_of_lt
        (Nat.mul_le_mul_left _ (Nat.sub_le ..)) hv))
    have h₂ := Nat.le_trans (joint_double (by omega : 0<q)) (h.before.halving_binary
      h.pair.right (by omega) (by omega : 26≤z-1) (Nat.lt_of_le_of_lt
        (Nat.mul_le_mul_left _ (Nat.sub_le ..)) hn))
    rcases h.drop_high hz hs hf hh with hl|hr
    · apply Nat.le_trans (Nat.mul_le_mul_right _ (h.ridge_origin (.inl he)))
      rw [Nat.mul_right_comm]
      apply Nat.le_trans (Nat.mul_le_mul_right _ (Nat.le_of_lt hl))
      exact Nat.le_trans (Nat.le_of_eq (by rw [show 6=3*2 by decide];ac_rfl))
        (Nat.mul_le_mul_right (3:Nat) (Nat.mul_le_mul_left (Q p (z-1)) h₂))
    rw [Nat.mul_comm p q]
    apply Nat.le_trans (Nat.mul_le_mul_right _ (h.symm.ridge_origin (.inl he')))
    rw [Nat.mul_right_comm,Nat.mul_comm (Q p (z-1))]
    apply Nat.le_trans (Nat.mul_le_mul_right _ (Nat.le_of_lt hr))
    exact Nat.le_trans (Nat.le_of_eq (by rw [show 6=3*2 by decide];ac_rfl))
      (Nat.mul_le_mul_right (3:Nat) (Nat.mul_le_mul_left (Q q (z-1)) h₁))
  rcases he with he|he
  · rw [previousRow,Nat.add_mul,Nat.mul_comm 3]
    refine Nat.add_le_add ?_ he
    rw [Nat.mul_assoc (Q p (z-1)*_),Nat.mul_mul_mul_comm,quot,quot]
    exact Nat.mul_le_mul (term_mono (prev_index hp h.base)) (term_mono (prev_index hq h.base))
  exact Nat.le_trans he (Nat.le_add_right ..)

end A211384Rounding
#print axioms A211384Rounding.Peak.row_fraction
