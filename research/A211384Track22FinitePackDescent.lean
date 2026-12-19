import A211384Track22FinitePackPrice
import A211384Track22FiniteInterp
import A211384Track22OffsetLCeilBox

/-!
# Bounding both primes at fixed base and obtaining an earlier composite
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}

/-- A computable bound depending only on the base, including the binary case. -/
def packProduct (z : Nat) :=
  max (oddBox z*oddBox z) (2*packBox (packCeiling z)*z)

theorem Peak.pack_product_cap (h : Peak p q z) (hz : 26≤z) (hb : 0<b)
    (hs : (test p q z).oneSided b) (hf : (test p q z).fits b) (hl : p≤q) :
    p*q*z<packProduct z := by
  by_cases hh : p=2
  · subst p
    have hh := Nat.mul_lt_mul_of_pos_left (h.pack_box hz hb hs hf) (by decide : 0<2)
    exact Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right hh (by omega))
      (Nat.le_max_right ..)
  exact Nat.lt_of_lt_of_le (h.offset_fixed_box (by have := h.pair.left.large;omega) hl)
    (Nat.le_max_left ..)

theorem Peak.earlier_pack_product (h : Peak p q z) (hz : 26≤z)
    (hc : ¬Nat.Prime z) (hs : (test p q z).oneSided (a (z-1)+2))
    (hl : p≤q) (ht : packProduct z≤p*q*z) : FailedComposite p q z ∧ Earlier (p*q*z) :=
  h.test_descent hz hc (fun hf=>Nat.not_le_of_lt (h.pack_product_cap hz (by omega) hs hf hl) ht)

theorem Peak.earlier_pack_prefix (h : Peak 2 q z) (hz : 26≤z)
    (hc : ¬Nat.Prime z) (hs : (test 2 q z).oneSided (a (z-1)+2))
    (hi : 1 < i) (hh : 2*i≤q) (hg : a (2*z)≤2*Q 2 i*a (z-1)) :
    FailedComposite 2 q z ∧ Earlier (2*q*z) :=
  h.test_descent hz hc (fun hf=>Nat.not_le_of_lt (h.pack_prefix hz (by omega) hs hf hi hh) hg)

theorem Peak.earlier_pack_pair (h : Peak 2 q z) (hw : Widest 2 q z) (hz : 26≤z)
    (hc : ¬Nat.Prime z) (hs : (test 2 q z).oneSided (a (z-1)+2))
    (ht : ¬ThreeDistinct z) (hh : packBox ((Q 2 z*Q 2 (q*z)-1)/2)≤q) :
    FailedComposite 2 q z ∧ Earlier (2*q*z) :=
  h.test_descent hz hc (fun hf=>Nat.not_le_of_lt (h.pack_box_pair hw hz (by omega) hs hf ht).2 hh)

theorem Peak.earlier_pack_four (h : Peak 2 q z) (hw : Widest 2 q z) (hz : 26≤z)
    (hc : ¬Nat.Prime z) (hs : (test 2 q z).oneSided (a (z-1)+2))
    (ht : ¬ThreeDistinct z) (hj : a z≤4*(a (z-1)+2)) (hh : packBox (2*Q 2 z)≤q) :
    FailedComposite 2 q z ∧ Earlier (2*q*z) := by
  apply h.test_descent hz hc
  intro hf
  have hu := (h.binary_price hw hz (by omega) hs hf ht).2
  exact Nat.not_le_of_lt (h.pack_box_unit hz (by omega) hs hf hj (by omega)) hh

end A211384Rounding
#print axioms A211384Rounding.Peak.pack_product_cap
#print axioms A211384Rounding.Peak.earlier_pack_product
#print axioms A211384Rounding.Peak.earlier_pack_prefix
#print axioms A211384Rounding.Peak.earlier_pack_pair
#print axioms A211384Rounding.Peak.earlier_pack_four
