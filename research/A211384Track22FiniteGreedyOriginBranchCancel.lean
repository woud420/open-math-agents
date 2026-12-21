import A211384Track22FiniteGreedyOriginBranchRatio

/-!
# Exact cancellation on each retained private chain
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

variable {l : Finset Nat} {D : Nat→Nat}

theorem origin_branch_mul_eq (D : Nat→Nat) (l e : Finset Nat) :
    (∏ u∈l,D u) = (∏ u∈l \ e,D u)*(∏ u∈l ∩ e,D u) := by
  rw [←Finset.sdiff_inter_self_left l e,Finset.prod_sdiff Finset.inter_subset_left]

theorem OriginBranchSet.cancel (h : OriginBranchSet D b p p z d k l) (hh : OriginStrip D b) (hp : IsPrime p)
    (hz : 0<z) (hi : i∈l) :
    originWeight z d k i *
      ((∏ u∈originUpperRim p l i,D (p*u))*(∏ u∈originLowerRim p l i,D u)) <
    originBranchCost D p z l i *
      ((∏ u∈originUpperRim p l i,D u)*(∏ u∈originLowerRim p l i,D (p*u))) := by
  have hp' := Nat.zero_lt_of_lt hp.large
  have hl : ∀ j∈l,0<j := fun _ hj=>((prime_rows_iff hz).mp (h.1 hj)).1.1
  have hx : Function.Injective (fun u=>p*u) := fun _ _ he=>Nat.mul_left_cancel hp' he
  have h₁ : originBranchMass D (p*p) l i = (∏ u∈originUpperRim p l i,D (p*u))*
      (∏ u∈originTill (p*p) l i ∩ originTill p l i,D u) := by
    rw [originBranchMass,origin_branch_mul_eq D _ (originTill p l i),
      (origin_till_edge hp hl hi).1,Finset.prod_image hx.injOn]
  have h₂ : originBranchMass D p l i = (∏ u∈originLowerRim p l i,D (p*u))*
      (∏ u∈originTill (p*p) l i ∩ originTill p l i,D u) := by
    rw [originBranchMass,origin_branch_mul_eq D _ (originTill (p*p) l i),
      (origin_till_edge hp hl hi).2,Finset.prod_image hx.injOn,Finset.inter_comm]
  have h₃ : originBranchMass D 1 l i = (∏ u∈originLowerRim p l i,D u)*
      (∏ u∈originTill p l i ∩ originTill 1 l i,D u) := by
    rw [originBranchMass,origin_branch_mul_eq D _ (originTill p l i),Finset.inter_comm,originLowerRim]
  have h₄ : originBranchMass D p l i = (∏ u∈originUpperRim p l i,D u)*
      (∏ u∈originTill p l i ∩ originTill 1 l i,D u) :=
    origin_branch_mul_eq ..
  have hu := h.ratio hh hp' hz hi
  rw [h₁,h₃] at hu
  conv at hu => rhs;arg 2;arg 1;rw [h₂]
  rw [h₄] at hu
  apply Nat.lt_of_mul_lt_mul_right (a:=(∏ u∈originTill p l i ∩ originTill 1 l i,D u)*
    (∏ u∈originTill (p*p) l i ∩ originTill p l i,D u))
  convert hu using 1 <;> ac_rfl

end A211384Rounding
#print axioms A211384Rounding.OriginBranchSet.cancel
