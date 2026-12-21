import A211384Track22FiniteReturnJump
import A211384Track22InterpPackLarge

/-!
# A joint bound for the two pre-jump terms at every pair of large rounded multiples
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

/-- Even allowing the full rounding error at the first multiple, both
predecessors and both pitches must be paid for together. -/
theorem return_bill {T L U : Nat} (h : ridgeBound x y k d U T L)
    (hk : 0<k) (hu : 2*k≤U) :
    2*T*(k*y+d*x)<L := by
  have hh := ridge_price_mono h.1 (Nat.le_refl (2*k)) hu
  have ht := Nat.lt_of_le_of_lt (Nat.mul_le_mul_left T hh)
    (by rw [←Nat.mul_assoc]
        exact Nat.mul_lt_mul_of_pos_right (h.2.1 hu) (by omega : 0<2*k-k))
  unfold ridgePrice at ht
  rw [show 2*k-k=k by omega] at ht
  apply Nat.lt_of_mul_lt_mul_right (a:=k*(U-k))
  exact Nat.lt_of_le_of_lt (Nat.le_of_eq (by ac_rfl))
    (Nat.lt_of_lt_of_le ht (Nat.le_of_eq (by ac_rfl)))

theorem Peak.return_bill (h : Peak p q z) (hz : 26≤z)
    (hs : (test p q z).oneSided (a (z-1)+2))
    (hf : (test p q z).fits (a (z-1)+2)) (ht : BothLarge p q z) :
    2*T p q z*(Q p z*a (q*z-1)+Q q z*a (p*z-1))<G p q z*previousRow p q z := by
  obtain ⟨_,hp,hq⟩ := h.step_resets (by omega) (by omega) hs hf
  rw [reset_quotient hp,reset_quotient hq]
  rcases hs with hs|hs
  · exact A211384Rounding.return_bill hs (pitch_pos h.pair.left.large (by omega)) ht.1
  rw [Nat.add_comm]
  exact A211384Rounding.return_bill hs (pitch_pos h.pair.right.large (by omega)) ht.2

theorem Peak.return_bill_unscaled (h : Peak p q z) (hz : 26≤z)
    (hs : (test p q z).oneSided (a (z-1)+2))
    (hf : (test p q z).fits (a (z-1)+2)) (ht : BothLarge p q z) :
    Q p z*a (q*z-1)+Q q z*a (p*z-1)<previousRow p q z := by
  apply Nat.lt_of_mul_lt_mul_left (a:=G p q z)
  exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ (h.crossing (by omega)).joint_half)
    (h.return_bill hz hs hf ht)

end A211384Rounding
#print axioms A211384Rounding.return_bill
#print axioms A211384Rounding.Peak.return_bill
#print axioms A211384Rounding.Peak.return_bill_unscaled
