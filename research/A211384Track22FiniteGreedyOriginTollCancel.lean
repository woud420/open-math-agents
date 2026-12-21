import A211384Track22FiniteGreedyOriginTollBoundary

/-!
# The only self-contributions come from multiplier ratios on the two ends of each private chain
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

variable {l : Finset Nat}

theorem origin_till_mul_eq (l e : Finset Nat) :
    (∏ u∈l,multiplier u) = (∏ u∈l \ e,multiplier u)*(∏ u∈l ∩ e,multiplier u) := by
  rw [←Finset.sdiff_inter_self_left l e,Finset.prod_sdiff Finset.inter_subset_left]

theorem OriginTillSet.cancel (h : OriginTillSet p p z d k l) (hp : IsPrime p)
    (hz : 0<z) (hi : i∈l) :
    originWeight z d k i *
      ((∏ u∈originUpperRim p l i,multiplier (p*u))*(∏ u∈originLowerRim p l i,multiplier u)) <
    originTillCost p z l i *
      ((∏ u∈originUpperRim p l i,multiplier u)*(∏ u∈originLowerRim p l i,multiplier (p*u))) := by
  have hp' := Nat.zero_lt_of_lt hp.large
  have hl : ∀ j∈l,0<j := fun _ hj=>((prime_rows_iff hz).mp (h.1 hj)).1.1
  have hx : Function.Injective (fun u=>p*u) := fun _ _ he=>Nat.mul_left_cancel hp' he
  have h₁ : originTillMass (p*p) l i = (∏ u∈originUpperRim p l i,multiplier (p*u))*
      (∏ u∈originTill (p*p) l i ∩ originTill p l i,multiplier u) := by
    rw [originTillMass,origin_till_mul_eq _ (originTill p l i),
      (origin_till_edge hp hl hi).1,Finset.prod_image hx.injOn]
  have h₂ : originTillMass p l i = (∏ u∈originLowerRim p l i,multiplier (p*u))*
      (∏ u∈originTill (p*p) l i ∩ originTill p l i,multiplier u) := by
    rw [originTillMass,origin_till_mul_eq _ (originTill (p*p) l i),
      (origin_till_edge hp hl hi).2,Finset.prod_image hx.injOn,Finset.inter_comm]
  have h₃ : originTillMass 1 l i = (∏ u∈originLowerRim p l i,multiplier u)*
      (∏ u∈originTill p l i ∩ originTill 1 l i,multiplier u) := by
    rw [originTillMass,origin_till_mul_eq _ (originTill p l i),Finset.inter_comm,originLowerRim]
  have h₄ : originTillMass p l i = (∏ u∈originUpperRim p l i,multiplier u)*
      (∏ u∈originTill p l i ∩ originTill 1 l i,multiplier u) :=
    origin_till_mul_eq ..
  have hu := h.ratio hp' hz hi
  rw [h₁,h₃] at hu
  conv at hu => rhs;arg 2;arg 1;rw [h₂]
  rw [h₄] at hu
  apply Nat.lt_of_mul_lt_mul_right (a:=(∏ u∈originTill p l i ∩ originTill 1 l i,multiplier u)*
    (∏ u∈originTill (p*p) l i ∩ originTill p l i,multiplier u))
  convert hu using 1 <;> ac_rfl

end A211384Rounding
#print axioms A211384Rounding.OriginTillSet.cancel
