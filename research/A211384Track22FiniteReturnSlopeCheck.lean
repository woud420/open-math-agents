import A211384Track22FiniteReturnSlopeOdd

/-!
# Descent from one misrounded odd step or the sum of local costs
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem Peak.return_single_drop (h : Peak 2 q z) (hz : 26≤z) (hc : ¬Nat.Prime z)
    (hs : (test 2 q z).oneSided (a (z-1)+2))
    (he : Q 2 (z-1)≤Q 2 z)
    (hl : q*(z-1)≤ i) (hu : i+1<q*z)
    (hd : Q 2 (i+1)≠Q 2 i+returnRound i)
    (hm : IsPrime (2*i+1) ∨ modulus (2*i+1)<
      Q 2 i*(a (i+1)-a i)+returnRound i*a (i+1)) :
    FailedComposite 2 q z ∧ Earlier (2*q*z) := by
  apply h.test_descent hz hc
  intro hf
  have hp := h.pair.right.large
  have hx := Nat.le_mul_of_pos_right q (by omega : 0<z-1)
  have hh := h.return_slope_order hz (by omega) hs hf he hl (by omega) hu
  have hi : 2≤ i := by omega
  have ht := Nat.lt_of_le_of_ne (return_round_cost hi hh) (Ne.symm hd)
  have hv := return_step_excess hi ht
  exact Nat.not_le_of_lt (hm.resolve_left hv.1) hv.2.2

theorem Peak.return_total_descent (h : Peak 2 q z) (hz : 26≤z) (hc : ¬Nat.Prime z)
    (hs : (test 2 q z).oneSided (a (z-1)+2))
    (he : Q 2 (z-1)≤Q 2 z)
    (hu : Q 2 z*a z≤2*(Q 2 (q*(z-1))+returnTotal q z)*a (z-1)) :
    FailedComposite 2 q z ∧ Earlier (2*q*z) :=
  h.test_descent hz hc fun hf=>Nat.not_le_of_lt (h.return_total hz (by omega) hs hf he).2 hu

end A211384Rounding
#print axioms A211384Rounding.Peak.return_single_drop
#print axioms A211384Rounding.Peak.return_total_descent
