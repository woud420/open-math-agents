import A211384Track22FiniteReturnSlopeCost

/-!
# A simultaneous budget for all local rounding increments
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

def returnSlope (q z : Nat) :=
  ∑ i∈Finset.Ico (q*(z-1)) (q*z-1), returnRound i

theorem Peak.return_slope_path (h : Peak 2 q z) (hz : 26≤z) (hb : 0<b)
    (hs : (test 2 q z).oneSided b) (hf : (test 2 q z).fits b)
    (he : Q 2 (z-1)≤Q 2 z) (hl : q*(z-1)≤j) (hu : j<q*z) :
    Q 2 (q*(z-1)) + (∑ i∈Finset.Ico (q*(z-1)) j,returnRound i) ≤ Q 2 j := by
  have hp := h.pair.right.large
  have hx := Nat.le_mul_of_pos_right q (by omega : 0<z-1)
  induction j,hl using Nat.le_induction with
  | base => simp
  | succ j hl ih =>
    have hh := h.return_slope_order hz hb hs hf he hl (Nat.le_succ j) hu
    have ht := return_round_cost (by omega) hh
    have hh := ih (by omega)
    rw [Finset.sum_Ico_succ_top hl]
    omega

theorem Peak.return_slope_price (h : Peak 2 q z) (hz : 26≤z) (hb : 0<b)
    (hs : (test 2 q z).oneSided b) (hf : (test 2 q z).fits b)
    (he : Q 2 (z-1)≤Q 2 z) :
    2*(Q 2 (q*(z-1))+returnSlope q z)*a (z-1)<Q 2 z*a z := by
  have hq := h.pair.right.large
  have hv := Nat.mul_pos (by omega : 0<q) (by omega : 0<z)
  have hl : q*(z-1)≤q*z-1 := by rw [Nat.mul_sub,Nat.mul_one];omega
  have hr := h.return_slope_path hz hb hs hf he hl (by omega)
  exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hr))
    (h.pack_top hz hb hs hf he hl (by omega))

end A211384Rounding
#print axioms A211384Rounding.Peak.return_slope_path
#print axioms A211384Rounding.Peak.return_slope_price
