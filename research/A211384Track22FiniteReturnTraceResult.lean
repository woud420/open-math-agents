import A211384Track22FiniteReturnTraceBound

/-!
# Three tie criteria without a fourfold bound on the jump
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem Peak.return_trace_uniform (h : Peak 2 q z) (hz : 26≤z) (hb : 0<b)
    (hs : (test 2 q z).oneSided b) (hf : (test 2 q z).fits b)
    (he : Q 2 (z-1)≤Q 2 z) (hq : z^161≤q^41)
    (hw : StrictBefore (2*q*z)) :
    16*((z-1).primeFactorsList.length*Nat.gcd (Q 2 q) (Q z (q-1)))*a (z-1)^2<
      Q 2 z*a z^2 :=
  return_trace_am (h.return_trace_middle hz hb hs hf he hq hw
    (Nat.gcd_dvd_left ..) (Nat.gcd_dvd_right ..))

theorem Peak.return_trace_descent (h : Peak 2 q z) (hz : 26≤z) (hc : ¬Nat.Prime z)
    (hs : (test 2 q z).oneSided (a (z-1)+2))
    (he : Q 2 (z-1)≤Q 2 z) (hq : z^161≤q^41)
    (hw : StrictBefore (2*q*z))
    (hdpos : 0<d) (hd : Q 2 q∣d*Q z (q-1))
    (hu : d*a z ≤ 2*(d+(z-1).primeFactorsList.length)*a (z-1)) :
    FailedComposite 2 q z ∧ Earlier (2*q*z) := by
  apply h.test_descent hz hc
  intro hf
  have hl := (h.return_tie_band hz (by omega) hs hf he hq).2.1
  have hi := Nat.le_mul_of_pos_right d hl
  have hv := h.return_trace_bound hz (by omega) hs hf he hq hw hdpos hd
  exact Nat.not_le_of_lt hv (Nat.le_trans hu
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (by omega))))

theorem Peak.return_trace_path_descent (h : Peak 2 q z) (hz : 26≤z) (hc : ¬Nat.Prime z)
    (hs : (test 2 q z).oneSided (a (z-1)+2))
    (he : Q 2 (z-1)≤Q 2 z) (hq : z^161≤q^41)
    (hw : StrictBefore (2*q*z))
    {l : List Nat} (hl : ∀ r∈l, 1<r) (hd : l.prod∣z-1)
    (hu : Q 2 z*a z≤2*(Q 2 q+returnCostSum q l)*a (z-1)) :
    FailedComposite 2 q z ∧ Earlier (2*q*z) :=
  h.test_descent hz hc fun hf => Nat.not_le_of_lt
    (h.return_trace_price hz (by omega) hs hf he hq hw hl hd) hu

end A211384Rounding
#print axioms A211384Rounding.Peak.return_trace_uniform
#print axioms A211384Rounding.Peak.return_trace_descent
#print axioms A211384Rounding.Peak.return_trace_path_descent
