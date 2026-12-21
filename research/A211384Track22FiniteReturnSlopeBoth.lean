import A211384Track22FiniteReturnSlopeCount

/-!
# One downward step in the final window gives descent without any cutoff
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

/-- A window containing no earlier equal divisor pair must pay both the
divisors below its first endpoint and the later rounding increments. -/
theorem Peak.return_slope_both (h : Peak 2 q z) (hz : 26≤z) (hb : 0<b)
    (hs : (test 2 q z).oneSided b) (hf : (test 2 q z).fits b)
    (he : Q 2 (z-1)≤Q 2 z) (hq : z^161≤q^41)
    (hw : StrictBefore (2*q*z)) {l : List Nat} (hl : ∀ r∈l, 1<r)
    (hd : l.prod=z-1) :
    2*(Q 2 q+returnCostSum q l+returnSlope q z)*a (z-1)<Q 2 z*a z := by
  have ho := (h.return_tie_band hz hb hs hf he hq).1
  have hr := return_trace_chain hz (return_band_hq h.base hq) ho hw hl hd.dvd
  rw [hd] at hr
  exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _
    (Nat.add_le_add_right hr _))) (h.return_slope_price hz hb hs hf he)

theorem Peak.return_slope_descent (h : Peak 2 q z) (hz : 26≤z) (hc : ¬Nat.Prime z)
    (hs : (test 2 q z).oneSided (a (z-1)+2))
    (he : Q 2 (z-1)≤Q 2 z)
    (ho : (∃ i j, q*(z-1)≤ i ∧ i≤j ∧ j<q*z ∧ Q 2 j<Q 2 i) ∨
      Q 2 z*a z≤2*(Q 2 (q*(z-1))+returnSlope q z)*a (z-1) ∨
      Q 2 (q*z)*a (q*z)≤(Q 2 (q*(z-1))+returnSlope q z)*a (q*z-1)) :
    FailedComposite 2 q z ∧ Earlier (2*q*z) := by
  apply h.test_descent hz hc
  intro hf
  rcases ho with ⟨i,j,hl,hm,hu,hh⟩|ho|ho
  · exact Nat.not_le_of_lt hh (h.return_slope_order hz (by omega) hs hf he hl hm hu)
  · exact Nat.not_le_of_lt (h.return_slope_price hz (by omega) hs hf he) ho
  exact Nat.not_le_of_lt (h.return_slope_strong hz (by omega) hs hf he) ho

end A211384Rounding
#print axioms A211384Rounding.Peak.return_slope_both
#print axioms A211384Rounding.Peak.return_slope_descent
