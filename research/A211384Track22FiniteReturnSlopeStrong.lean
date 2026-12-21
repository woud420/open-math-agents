import A211384Track22FiniteReturnSlopePath

/-!
# The charge remains valid at the last adjacent term
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

/-- The slope has a second independent budget at the final reset, measured
using the actual preceding term rather than the preceding row of the test. -/
theorem Peak.return_slope_strong (h : Peak 2 q z) (hz : 26≤z) (hb : 0<b)
    (hs : (test 2 q z).oneSided b) (hf : (test 2 q z).fits b)
    (he : Q 2 (z-1)≤Q 2 z) :
    (Q 2 (q*(z-1))+returnSlope q z)*a (q*z-1) < Q 2 (q*z)*a (q*z) := by
  have hq := h.pair.right.large
  have hv := Nat.mul_pos (by omega : 0<q) (by omega : 0<z)
  have hl : q*(z-1)≤q*z-1 := by rw [Nat.mul_sub,Nat.mul_one];omega
  have hr := h.return_slope_path hz hb hs hf he hl (by omega)
  refine Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ hr) ?_
  rw [quot,quot]
  exact Nat.lt_of_add_one_le (Nat.le_trans (Nat.add_le_add_left
    (by omega : 1≤2*(q*z)-2*(q*z-1)) _) (gap (by omega)))

theorem Peak.return_slope_even (h : Peak 2 q z) (hz : 26≤z) (hb : 0<b)
    (hs : (test 2 q z).oneSided b) (hf : (test 2 q z).fits b)
    (he : Q 2 (z-1)≤Q 2 z) (ho : 2∣z) :
    2*(Q 2 q+returnSlope q z)*a (z-1)<Q 2 z*a z := by
  have hh := (h.return_trace_edge hz hb hs hf ho (dvd_refl (z-1))).1
  exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _
    (Nat.add_le_add_right hh _))) (h.return_slope_price hz hb hs hf he)

end A211384Rounding
#print axioms A211384Rounding.Peak.return_slope_strong
#print axioms A211384Rounding.Peak.return_slope_even
