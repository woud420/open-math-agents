import A211384Track22FiniteReturnSlopeBalance

/-!
# The sum of preceding rounding and odd greedy payments determines the final quotient
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

def returnTotal (q z : Nat) :=
  ∑ i∈Finset.Ico (q*(z-1)) (q*z-1),returnBalance i

theorem Peak.return_total_exact (h : Peak 2 q z) (hz : 26≤z) (hb : 0<b)
    (hs : (test 2 q z).oneSided b) (hf : (test 2 q z).fits b)
    (he : Q 2 (z-1)≤Q 2 z) (hl : q*(z-1)≤j) (hu : j<q*z) :
    Q 2 (q*(z-1)) + (∑ i∈Finset.Ico (q*(z-1)) j,returnBalance i) = Q 2 j := by
  have hp := h.pair.right.large
  have hx := Nat.le_mul_of_pos_right q (by omega : 0<z-1)
  induction j,hl using Nat.le_induction with
  | base => simp
  | succ j hl ih =>
    have hh := h.return_slope_order hz hb hs hf he hl (Nat.le_succ j) hu
    have ht := return_balance_exact (by omega) hh
    have hh := ih (by omega)
    rw [Finset.sum_Ico_succ_top hl]
    omega

theorem Peak.return_total (h : Peak 2 q z) (hz : 26≤z) (hb : 0<b)
    (hs : (test 2 q z).oneSided b) (hf : (test 2 q z).fits b)
    (he : Q 2 (z-1)≤Q 2 z) :
    Q 2 (q*(z-1))+returnTotal q z=Q 2 (q*z-1) ∧
    2*(Q 2 (q*(z-1))+returnTotal q z)*a (z-1)<Q 2 z*a z := by
  have hq := h.pair.right.large
  have hv := Nat.mul_pos (by omega : 0<q) (by omega : 0<z)
  have hl : q*(z-1)≤q*z-1 := by rw [Nat.mul_sub,Nat.mul_one];omega
  have hr := h.return_total_exact hz hb hs hf he hl (by omega)
  refine ⟨hr,?_⟩
  rw [returnTotal,hr]
  exact h.pack_top hz hb hs hf he hl (by omega)

theorem return_balance_ge (i : Nat) : returnStep i≤returnBalance i :=
  Nat.le_add_right ..

end A211384Rounding
#print axioms A211384Rounding.Peak.return_total_exact
#print axioms A211384Rounding.Peak.return_total
#print axioms A211384Rounding.return_balance_ge
