import A211384Track22FiniteReturnSlopeStrong

/-!
# Counting the interior pitches missing from their preceding quotient
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

def returnUnpaid (q z : Nat) := (Finset.Ico (q*(z-1)) (q*z-1)).filter
    (fun i=>¬K 2 (i+1)∣Q 2 i)

theorem return_slope_count (q z : Nat) :
    (returnUnpaid q z).card≤returnSlope q z := by
  unfold returnSlope
  apply Nat.le_trans _ (Finset.sum_le_sum_of_subset
    (show returnUnpaid q z⊆Finset.Ico (q*(z-1)) (q*z-1) from Finset.filter_subset _ _))
  have hh : (returnUnpaid q z).card=∑ _i∈returnUnpaid q z, 1 := by simp
  rw [hh]
  apply Finset.sum_le_sum
  intro i hi
  exact Nat.one_le_iff_ne_zero.mpr (fun he=>(Finset.mem_filter.mp hi).2
    (return_round_zero.mp he))

theorem Peak.return_slope_count (h : Peak 2 q z) (hz : 26≤z) (hb : 0<b)
    (hs : (test 2 q z).oneSided b) (hf : (test 2 q z).fits b)
    (he : Q 2 (z-1)≤Q 2 z) (hq : z^161≤q^41) :
    2*(Q 2 z*tieGap q z+(returnUnpaid q z).card)*a (z-1)<Q 2 z*a z := by
  obtain ⟨ho,_,hl,_⟩ := h.return_tie_band hz hb hs hf he hq
  exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _
    (Nat.add_le_add hl (A211384Rounding.return_slope_count q z))))
    (h.return_slope_even hz hb hs hf he ho)

end A211384Rounding
#print axioms A211384Rounding.return_slope_count
#print axioms A211384Rounding.Peak.return_slope_count
