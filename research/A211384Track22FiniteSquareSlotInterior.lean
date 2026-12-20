import A211384Track22FiniteSquareSlotResult
import A211384Track22OriginTall

/-!
# Interior costs from the exact slot remainder

A small relative remainder gives a short interior on both sides, even with only one slot.
-/
namespace A211384Rounding
variable {p q z s t g A B P V y : ℕ}

private theorem area_remainder_raw (hh : g*(y+2)≤t*(y+2+s))
    (hr : t*(A*B)<g*(P*V*(y+1))*(y+2)) (hs : s+2≤y) :
    A*B<P*V*((y+(s+4))*y) := by
  have h₁ := Nat.mul_le_mul_right (P*V*(y+1)) hh
  have h₂ := Nat.mul_le_mul_left (t*P*V) hs
  apply Nat.lt_of_mul_lt_mul_left (a:=t)
  linarith

theorem Peak.remainder_area (h : Peak p q z) (hz : 27≤z)
    (hs : (test p q z).oneSided (a (z-1)+2))
    (hf : (test p q z).fits (a (z-1)+2))
    (hb : s+2≤a (z-1)) (hi : LowRemainder p q z s) :
    a (p*z-1)*a (q*z-1)<Q p (z-1)*Q q (z-1)*((a (z-1)+(s+4))*a (z-1)) := by
  have hc := h.crossing (by omega)
  exact area_remainder_raw (hc.ratio_slots hi) (Nat.lt_of_lt_of_le
    (hc.area (by omega) hs hf) (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _
      (h.row_area hz hs hf)))) hb

theorem Peak.remainder_interior (h : Peak p q z) (hz : 27≤z)
    (hs : (test p q z).oneSided (a (z-1)+2))
    (hf : (test p q z).fits (a (z-1)+2))
    (hb : s+2≤a (z-1)) (hi : LowRemainder p q z s) :
    Q q (z-1)*interior p z+Q p (z-1)*interior q z<
      (s+4)*(Q p (z-1)*Q q (z-1)) := by
  have ht := h.remainder_area hz hs hf hb hi
  rw [interval_decompose h.pair.left.large h.base,
    interval_decompose h.pair.right.large h.base] at ht
  apply Nat.lt_of_mul_lt_mul_right (a:=a (z-1))
  linarith [Nat.zero_le (interior p z * interior q z)]

end A211384Rounding
#print axioms A211384Rounding.Peak.remainder_area
#print axioms A211384Rounding.Peak.remainder_interior
