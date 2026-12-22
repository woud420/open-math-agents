import A211384Track22FinitePowerQuotientObstruction

/-!
# Reversed residue order

For p<q<t with q mod (p-1) divided by q smaller than the
corresponding fraction for t, deleting pq or pt strictly
lowers excess. There is no factor-size restriction.
-/

namespace A211384Rounding.PowerLoss

variable {n p q t r s x y : ℕ}

theorem residue_choice (hn : 0 < n) (ho : ¬2 ∣ n) (hr : r.Prime)
    (hs : a n = r^s) (hp : p.Prime) (hq : q.Prime) (ht : t.Prime)
    (hl : p < q) (hu : q < t) (hx : n = p*q*t*x)
    (hb : q%(p-1)*t ≤ t%(p-1)*q) :
    excess r (t*x) < excess r n ∨ excess r (q*x) < excess r n := by
  have hx₀ := Nat.pos_of_mul_pos_left (hx ▸ hn : 0 < p*q*t*x)
  have hi : n = p*q*(t*x) := by rw [← Nat.mul_assoc,← hx]
  have hj : n = p*t*(q*x) := by rw [← Nat.mul_assoc,Nat.mul_right_comm p t,← hx]
  have hdp := Nat.dvd_trans (Nat.dvd_mul_right p q) (show p*q ∣ n from ⟨_,hi⟩)
  have hdq := Nat.dvd_trans (Nat.dvd_mul_left q p) (show p*q ∣ n from ⟨_,hi⟩)
  have hdt := Nat.dvd_trans (Nat.dvd_mul_left t p) (show p*t ∣ n from ⟨_,hj⟩)
  apply deletion_test hn ho hr hs hp hq hp ht hl (hl.trans hu) hi hj
  · have h₁ := ExactFactors.distinct_offsets hp (odd_factor ho hp hdp) hq ht hl hu hx₀
    refine lt_of_le_of_ne ?_ h₁
    rw [← Nat.mul_assoc,← Nat.mul_assoc]
    exact Nat.mul_le_mul_right _ hb
  have h₂ := term_mono hu.le
  rw [ExactFactors.weight_eq hr hs hdq,ExactFactors.weight_eq hr hs hdt] at h₂
  exact Nat.mul_le_mul_left _ (Nat.add_le_add_right
    (Nat.div_le_div_right ((Nat.pow_le_pow_iff_right hr.one_lt).mp h₂)) 1)

theorem same_interval (hp₃ : 3 ≤ p) (hl : p < q)
    (hu : q < t) (he : q/(p-1) = t/(p-1)) :
    q%(p-1)*t < t%(p-1)*q := by
  have hd := Nat.div_add_mod q (p-1)
  have hd' := Nat.div_add_mod t (p-1)
  rw [← he] at hd'
  have hh := Nat.mod_lt q (show 0 < p-1 by omega)
  have h₁ : 0 < (p-1)*(q/(p-1)) := by omega
  have h₂ := Nat.mul_lt_mul_of_pos_left hu h₁
  have h₃ := congrArg (·*t) hd
  have h₄ := congrArg (·*q) hd'
  rw [Nat.add_mul] at h₃
  rw [Nat.add_mul,Nat.mul_comm t] at h₄
  omega

end A211384Rounding.PowerLoss

#print axioms A211384Rounding.PowerLoss.residue_choice
