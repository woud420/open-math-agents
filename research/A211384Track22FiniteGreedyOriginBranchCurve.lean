import A211384Track22FiniteGreedyOriginBranchCancel

/-!
# Two exact endpoint tests for every retained private chain
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

variable {l : Finset Nat} {D : Nat→Nat}

theorem OriginBranchSet.curve (h : OriginBranchSet D b p p z d k l) (hs : OriginStrip D b) (hp : IsPrime p)
    (hz : 0<z) (hi : i∈l) (hh : OriginCutHere p z l i) :
    originWeight z d k i *
      (∏ u∈originTipping p l i,D (p*(p*u))*D u) <
    originBranchCost D p z l i * (∏ u∈originTipping p l i,D (p*u)^2) := by
  have hv : ∀ j∈l,0<j := fun _ hj=>((prime_rows_iff hz).mp (h.1 hj)).1.1
  have hx : Function.Injective (fun u=>p*u) :=
    fun _ _ he=>Nat.mul_left_cancel (Nat.zero_lt_of_lt hp.large) he
  have hu := h.cancel hs hp hz hi
  rw [origin_till_bottom hp hz h.1 hi hh,origin_till_tip hp hv hi,
    Finset.prod_image hx.injOn,Finset.prod_image hx.injOn] at hu
  simp only [pow_two,Finset.prod_mul_distrib]
  exact hu

theorem OriginBranchSet.fall (h : OriginBranchSet D b p p z d k l) (hs : OriginStrip D b) (hp : IsPrime p)
    (hz : 0<z) (hi : i∈l) (hh : ¬OriginCutHere p z l i) :
    originWeight z d k i * (∏ u∈originTipping p l i,D (p*(p*u))) <
    originBranchCost D p z l i * (∏ u∈originTipping p l i,D (p*u)) := by
  have hv : ∀ j∈l,0<j := fun _ hj=>((prime_rows_iff hz).mp (h.1 hj)).1.1
  have hx : Function.Injective (fun u=>p*u) :=
    fun _ _ he=>Nat.mul_left_cancel (Nat.zero_lt_of_lt hp.large) he
  have hu := h.cancel hs hp hz hi
  rw [origin_till_absent hp hz h.1 hi hh,origin_till_tip hp hv hi,
    Finset.prod_image hx.injOn,Finset.prod_image hx.injOn,Finset.prod_empty,Finset.prod_empty,
    Nat.mul_one,Nat.mul_one] at hu
  exact hu

end A211384Rounding
#print axioms A211384Rounding.OriginBranchSet.curve
#print axioms A211384Rounding.OriginBranchSet.fall
