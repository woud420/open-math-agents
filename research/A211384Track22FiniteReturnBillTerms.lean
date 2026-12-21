import A211384Track22FiniteReturnBill

/-!
# Fractional drops in the two quotients at a pair of large multiples
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

/-- The two interior increments together cover the whole additive term in
the preceding row. -/
def ReturnBillPaid (p q z : Nat) :=
  a (p*q)≤Q p z*interior q z+Q q z*interior p z

theorem Peak.return_bill_paid (h : Peak 2 q z) (hz : 26≤z) : ReturnBillPaid 2 q z := by
  have hq := h.pair.right.large
  have ho := h.pair.odd
  have hn := lt_index (by decide : 1<2) (Nat.mul_pos (by omega : 0<q) (by omega : 0<z))
  rw [←Nat.mul_assoc] at hn
  have hu := h.before.halving_binary h.pair.right (by omega) hz hn
  have := Nat.le_mul_of_pos_right (Q q z)
    (interior_minimum (by decide : 1<2) (by omega : 1<z))
  unfold ReturnBillPaid
  omega

theorem ReturnBillPaid.swap (h : ReturnBillPaid p q z) : ReturnBillPaid q p z := by
  unfold ReturnBillPaid at *
  rwa [Nat.mul_comm q p,Nat.add_comm]

def ReturnTerms (p q z : Nat) :=
  2*T p q z*(Q p z*Q q (z-1)+Q q z*Q p (z-1)) <
    G p q z*(Q p (z-1)*Q q (z-1))

theorem Peak.return_terms (h : Peak p q z) (hz : 26≤z)
    (hs : (test p q z).oneSided (a (z-1)+2))
    (hf : (test p q z).fits (a (z-1)+2)) (ht : BothLarge p q z)
    (ha : ReturnBillPaid p q z) : ReturnTerms p q z := by
  have hu := h.return_bill hz hs hf ht
  have hv := Nat.mul_le_mul (h.crossing (by omega)).joint_half ha
  rw [interval_decompose h.pair.left.large h.base,
    interval_decompose h.pair.right.large h.base,previousRow] at hu
  unfold ReturnTerms
  apply Nat.lt_of_mul_lt_mul_right (a:=a (z-1))
  linarith

theorem ReturnTerms.swap (h : ReturnTerms p q z) : ReturnTerms q p z := by
  unfold ReturnTerms T G C L at *
  rwa [Nat.mul_comm q p,Nat.lcm_comm (a (q*z)),Nat.gcd_comm (Q q z),
    Nat.mul_comm (Q q (z-1)),Nat.add_comm]

end A211384Rounding
#print axioms A211384Rounding.Peak.return_bill_paid
#print axioms A211384Rounding.ReturnBillPaid.swap
#print axioms A211384Rounding.Peak.return_terms
#print axioms A211384Rounding.ReturnTerms.swap
