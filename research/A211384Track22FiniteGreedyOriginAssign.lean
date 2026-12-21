import A211384Track22FiniteGreedyOriginDebtResult

/-!
# An exact multiplicative splitting of lcm levels by their first supplier
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

variable {l e : Finset Nat} {D : Nat→Nat}

def originPriorLcm (l : Finset Nat) (D : Nat→Nat) (i : Nat) :=
  (l.filter (fun j=>j< i)).lcm D
def originAssign (l : Finset Nat) (D : Nat→Nat) (i : Nat) :=
  residual (D i) (originPriorLcm l D i)

theorem origin_assign_pos (h : 0<D i) (l : Finset Nat) : 0<originAssign l D i :=
  Nat.pos_of_dvd_of_pos (residual_dvd ..) h

theorem origin_assign_all (h : ∀ i∈l,0<D i) : (∏ i∈l,originAssign l D i) = l.lcm D := by
  induction l using Finset.induction_on_max with
  | empty => simp
  | insert x l hl ih =>
    have hx : x∉l := fun h=>Nat.lt_irrefl _ (hl x h)
    have hv : ∀ i∈l,originAssign (insert x l) D i=originAssign l D i := by
      intro i hi
      unfold originAssign originPriorLcm
      rw [Finset.filter_insert,if_neg (not_lt.mpr (hl i hi).le)]
    have hu : (insert x l).filter (fun i=>i<x) = l := by
      rw [Finset.filter_insert,if_neg (Nat.lt_irrefl _),Finset.filter_true_of_mem hl]
    rw [Finset.prod_insert hx,Finset.prod_congr rfl hv,ih (fun _ hi=>h _
      (Finset.mem_insert_of_mem hi)),originAssign,originPriorLcm,hu,
      rise_residual_lcm (h x (Finset.mem_insert_self ..)),Finset.lcm_insert]
    rfl

theorem origin_assign_subset (he : e⊆l) (h : ∀ i∈l,0<D i) :
    (∏ i∈e,originAssign l D i) ∣ e.lcm D := by
  rw [←origin_assign_all (fun _ hi=>h _ (he hi))]
  apply Finset.prod_dvd_prod_of_dvd
  intro i hi
  exact corner_restrict (h i (he hi)) (h i (he hi)) (Nat.dvd_refl _)
    (Finset.lcm_dvd (fun _ hu=>Finset.dvd_lcm
      (Finset.mem_filter.mpr ⟨he (Finset.mem_filter.mp hu).1,(Finset.mem_filter.mp hu).2⟩)))

end A211384Rounding
#print axioms A211384Rounding.origin_assign_all
#print axioms A211384Rounding.origin_assign_subset
