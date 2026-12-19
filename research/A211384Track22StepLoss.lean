import A211384Track22StepSemi

/-!
# An original rounding failure for any positive argument at a semiprime
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}

theorem Peak.step_failure (h : Peak p q z) (hz : 11≤z) (hb : 0<b)
    (hs : (test p q z).oneSided b) (ht : 5*a z≤9*a (z-1)) :
    ¬(test p q z).fits b := by
  intro hf
  exact Nat.not_lt_of_ge ht
    (h.ridge_ratio_at (by omega) hb hs hf (by decide) (by omega))

theorem Peak.step_loss (h : Peak p q (r*t)) (hz : 11≤r*t)
    (hr : IsPrime r) (ht : IsPrime t) (hb : 0<b)
    (hs : (test p q (r*t)).oneSided b) :
    ¬(test p q (r*t)).fits b := by
  have hn := lt_index (show 1<p*q from Nat.lt_of_lt_of_le h.pair.left.large
    (Nat.le_mul_of_pos_right _ (by have := h.pair.right.large;omega))) (by omega : 0<r*t)
  exact h.step_failure hz hb hs (h.before.step_semi hr ht hn)

theorem Peak.step_base (h : Peak p q (r*t)) (hz : 11≤r*t)
    (hr : IsPrime r) (ht : IsPrime t)
    (hs : (test p q (r*t)).oneSided (a (r*t-1)+2)) :
    (∀ d, 0<d → ¬(test p q (r*t)).fits (proposal a (r*t) d (r*t))) ∧
      a (r*t)=a (r*t-1)+1 := by
  have hc := h.crossing (by omega)
  exact hc.ridge_base hs fun he=>h.step_loss hz hr ht (by omega) hs
    (hc.reset he.1 he.2 (by omega))

end A211384Rounding
#print axioms A211384Rounding.Peak.step_failure
#print axioms A211384Rounding.Peak.step_loss
#print axioms A211384Rounding.Peak.step_base
