import A211384Track22FiniteSquareCollide
import A211384Track22FinitePackPrice
import A211384Track22FiniteInterp

/-!
# A growth obstruction at a passing binary peak

A successful rounding proposal forces a bound on the entire prefix at
the first loss, with no restriction on the factors of z. For q≥5 use
the last five indices of the final q-block. A separate estimate handles
the exact jump size in place of the ceiling.
-/
namespace A211384Rounding

variable {n x y b c e q z w p k d : Nat}

theorem Peak.two_ceiling (h : Peak 2 q z) (hz : 26≤z) (hq : 5≤q)
    (hb : 0<b) (hs : (test 2 q z).oneSided b) (hf : (test 2 q z).fits b) :
    a (2*q*z)<(Q 2 (q*z)*packCeiling z)^(13*Nat.log 2 (q*z-5)+2) := by
  have hx := Nat.mul_le_mul hq hz
  have hl : q*(z-1)≤q*z-5 := by rw [Nat.mul_sub,Nat.mul_one];omega
  have ht := h.pack_inside hz hb hs hf hl (by omega)
  have hi : Q 2 (q*z-5)≤packCeiling z := by
    have hw := positive (by omega : 0<z-1)
    apply (Nat.le_div_iff_mul_le (by omega : 0<2*a (z-1))).mpr
    rw [Nat.mul_left_comm,←Nat.mul_assoc]
    omega
  rw [Nat.mul_assoc]
  exact h.before.two_last (by omega) (by omega) (by omega)
    (by rw [Nat.mul_assoc]) hi (Nat.le_refl _)

theorem Peak.two_growth (h : Peak 2 q z) (hz : 26≤z) (hq : 5≤q)
    (hb : 0<b) (hs : (test 2 q z).oneSided b) (hf : (test 2 q z).fits b)
    (hu : 0<k) (hj : k*a z≤d*a (z-1)) :
    a (2*q*z)<(Q 2 (q*z)*((Q 2 z*d-1)/(2*k)))^(13*Nat.log 2 (q*z-5)+2) := by
  have hi := pack_ceiling_price hz hu hj
  have ht : packCeiling z≤(Q 2 z*d-1)/(2*k) := by
    apply (Nat.le_div_iff_mul_le (by omega : 0<2*k)).mpr
    rw [Nat.mul_comm];omega
  exact Nat.lt_of_lt_of_le (h.two_ceiling hz hq hb hs hf)
    (Nat.pow_le_pow_left (Nat.mul_le_mul_left _ ht) _)

theorem Peak.two_descent (h : Peak 2 q z) (hz : 26≤z) (hq : 5≤q)
    (hc : ¬Nat.Prime z) (hs : (test 2 q z).oneSided (a (z-1)+2))
    (ha : (Q 2 (q*z)*packCeiling z)^(13*Nat.log 2 (q*z-5)+2)≤a (2*q*z)) :
    FailedComposite 2 q z ∧ Earlier (2*q*z) :=
  h.test_descent hz hc fun hf=>Nat.not_lt_of_ge ha (h.two_ceiling hz hq (by omega) hs hf)

end A211384Rounding
#print axioms A211384Rounding.Peak.two_ceiling
#print axioms A211384Rounding.Peak.two_growth
#print axioms A211384Rounding.Peak.two_descent
