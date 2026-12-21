import A211384Track22FiniteReturnTraceChain

/-!
# A common divisor of the two adjacent quotients costs at every strict step
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem return_trace_multiplier (hq : 1<q) (hl : 0<tieGap q z)
    (hd : b∣Q 2 q) (hu : b∣Q z (q-1))
    (hx : 0< i) (hv : r*i∣z-1) :
    b ≤ returnCost (q*i) r*tieGap q z := by
  have he := return_trace_descends hq hv
  have hs := Nat.dvd_trans he (return_cost_higher hq hx)
  have hp := return_trace_positive (Nat.lt_of_lt_of_le hq (Nat.le_mul_of_pos_right q hx)) r
  exact Nat.le_of_dvd (Nat.mul_pos hp hl)
    (Nat.dvd_trans (Nat.dvd_gcd hd hu)
      (Nat.dvd_trans (return_trace_bill hq) (Nat.mul_dvd_mul_right hs _)))

theorem return_trace_lower (hq : 1<q) (hz : 1<z) (hl : 0<tieGap q z)
    (hd : b∣Q 2 q) (hu : b∣Q z (q-1))
    {l : List Nat} (hv : l.prod∣z-1) :
    l.length*b ≤ returnCostSum q l*tieGap q z := by
  induction l with
  | nil => simp
  | cons r l ih =>
    rw [List.prod_cons] at hv
    have hm := Nat.pos_of_dvd_of_pos hv (by omega : 0<z-1)
    have hh := return_trace_multiplier hq hl hd hu (Nat.pos_of_mul_pos_left hm)
      hv
    have ht := ih (Nat.dvd_trans (Nat.dvd_mul_left _ r) hv)
    rw [returnCostSum,List.length_cons,Nat.succ_mul,Nat.add_mul]
    omega

end A211384Rounding
#print axioms A211384Rounding.return_trace_multiplier
#print axioms A211384Rounding.return_trace_lower
