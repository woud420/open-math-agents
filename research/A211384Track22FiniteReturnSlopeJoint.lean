import A211384Track22FiniteReturnSlopeBoth

/-!
# Combining the denominator and rounding costs without bounding the jump
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem Peak.return_slope_joint (h : Peak 2 q z) (hz : 26≤z) (hb : 0<b)
    (hs : (test 2 q z).oneSided b) (hf : (test 2 q z).fits b)
    (he : Q 2 (z-1)≤Q 2 z) (hq : z^161≤q^41)
    (hw : StrictBefore (2*q*z))
    (hd : d∣Q 2 q) (hu : d∣Q z (q-1)) :
    2*(Q 2 z*tieGap q z^2+(z-1).primeFactorsList.length*d+
      returnSlope q z*tieGap q z)*a (z-1)<Q 2 z*a z*tieGap q z := by
  obtain ⟨_,hl,hg,_⟩ := h.return_tie_band hz hb hs hf he hq
  have hv := Nat.prod_primeFactorsList (by omega : z-1≠0)
  have hp (r : Nat) (hr : r∈(z-1).primeFactorsList) : 1<r :=
    (Nat.prime_of_mem_primeFactorsList hr).one_lt
  have hh := h.return_slope_both hz hb hs hf he hq hw hp hv
  have ht := return_trace_lower h.pair.right.large h.base hl hd hu hv.dvd
  have hi := Nat.mul_le_mul_right (tieGap q z) hg
  rw [Nat.pow_two,←Nat.mul_assoc (Q 2 z)]
  have hx := Nat.mul_lt_mul_of_pos_right hh hl
  rw [Nat.mul_right_comm _ (a _),Nat.mul_assoc 2,Nat.add_mul,Nat.add_mul] at hx
  exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _
    (Nat.add_le_add_right (Nat.add_le_add hi ht) _))) hx

theorem Peak.return_slope_joint_descent (h : Peak 2 q z) (hz : 26≤z) (hc : ¬Nat.Prime z)
    (hs : (test 2 q z).oneSided (a (z-1)+2))
    (he : Q 2 (z-1)≤Q 2 z) (hq : z^161≤q^41)
    (hw : StrictBefore (2*q*z))
    (hu : Q 2 z*a z*tieGap q z≤2*(Q 2 z*tieGap q z^2+
      (z-1).primeFactorsList.length*Nat.gcd (Q 2 q) (Q z (q-1))+
      returnSlope q z*tieGap q z)*a (z-1)) :
    FailedComposite 2 q z ∧ Earlier (2*q*z) :=
  h.test_descent hz hc fun hf=>Nat.not_le_of_lt
    (h.return_slope_joint hz (by omega) hs hf he hq hw
      (Nat.gcd_dvd_left ..) (Nat.gcd_dvd_right ..)) hu

end A211384Rounding
#print axioms A211384Rounding.Peak.return_slope_joint
#print axioms A211384Rounding.Peak.return_slope_joint_descent
