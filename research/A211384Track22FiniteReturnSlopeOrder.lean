import A211384Track22FiniteReturnSlope

/-!
# All binary quotients are nondecreasing inside the final window
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem Peak.return_slope_base (h : Peak 2 q z) (hz : 26≤z) (hb : 0<b)
    (hs : (test 2 q z).oneSided b) (hf : (test 2 q z).fits b)
    (he : Q 2 (z-1)≤Q 2 z) (hl : q*(z-1)≤ i) :
    Q 2 z*a z*a (2*q)≤a i*a 8 := by
  have hv : 24≤q := Nat.le_of_not_gt fun ht =>
    Nat.not_le_of_lt (h.pack_small_strict hz hb hs hf (by omega)) he
  have hu := lt_index (by decide : 1<2) (Nat.mul_pos (by omega : 0<q) (by omega : 0<z))
  rw [←Nat.mul_assoc] at hu
  have ht := h.before.return_slope (h.pack_base hz hb hs hf).1 hv hu
  rw [quot]
  exact Nat.le_trans ht (Nat.mul_le_mul_right _ (term_mono hl))

theorem Peak.return_slope_order (h : Peak 2 q z) (hz : 26≤z) (hb : 0<b)
    (hs : (test 2 q z).oneSided b) (hf : (test 2 q z).fits b)
    (he : Q 2 (z-1)≤Q 2 z)
    (hl : q*(z-1)≤ i) (hh : i≤j) (hu : j<q*z) :
    Q 2 i ≤ Q 2 j := by
  apply Nat.le_of_not_lt
  intro hd
  have h₀ := (h.pack_base hz hb hs hf).2
  have h₁ := ((h.strict_or_half hz hb hs hf).1.resolve_left (Nat.not_lt_of_ge he)).2.2
  have h₂ := h.return_slope_base hz hb hs hf he hl
  have h₃ := h.pack_top hz hb hs hf he (Nat.le_trans hl hh) hu
  have h₄ := pack_decrease hl hh hu hd
  have h₅ := Nat.le_mul_of_pos_right (2*Q 2 j) (positive (by omega : 0<z-1))
  have h₆ := Nat.lt_of_le_of_lt h₅ h₃
  have h₇ := Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right h₆
    (positive (by have := h.pair.right.large;omega : 0<2*q))) h₂
  have h₈ := Nat.lt_of_lt_of_le h₇ (Nat.mul_le_mul_right _ h₄)
  have h₉ := Nat.mul_le_mul_left (Q 2 j) (Nat.le_of_lt h₁)
  rw [Nat.mul_left_comm] at h₉
  have hv := Nat.mul_le_mul_right (Q 2 j*interior q z) h₀
  rw [show a 8=18 by decide,Nat.mul_assoc 2,Nat.mul_comm _ 18] at h₈
  omega

end A211384Rounding
#print axioms A211384Rounding.Peak.return_slope_base
#print axioms A211384Rounding.Peak.return_slope_order
