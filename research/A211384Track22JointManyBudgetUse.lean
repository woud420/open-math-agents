import A211384Track22JointManyBudget

/-!
# The certified budget covers every pair of endpoint counts
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}

theorem many_budget_congr (h : p%3=1 ↔ q%3=1) (i : Nat) :
    manyBudget p i=manyBudget q i := by
  have hh : ∀ a b : Nat, (if p%3=1 then a else b)=(if q%3=1 then a else b) := by
    intros; simp only [h]
  unfold manyBudget
  split <;> first | rfl | apply hh

theorem many_check (p : Nat) : manyCheck p=true := by
  obtain ⟨q,h₁,h₂⟩ : ∃ q, (p%3=1 ↔ q%3=1) ∧ manyCheck q=true := by
    by_cases h : p%3=1
    · exact ⟨1,by omega,many_check_one⟩
    exact ⟨2,by omega,many_check_two⟩
  by_cases he : p=q
  · rwa [he]
  simp only [manyCheck,manyWeight,manyLevel,manyDepth,manyLoss,manyExtra,h₁,
    many_budget_congr h₁]
  exact h₂

theorem many_budget (p : Nat) (hi : i≤30) :
    manyBudget p i≤9970*manyScale ∧
    ∀ j, j<i → manyBudget p j+(i-j)*manyWeight p i j≤manyBudget p i := by
  have hh := List.all_eq_true.mp (many_check p) i (List.mem_range.mpr (by omega))
  simp only [Bool.and_eq_true] at hh
  obtain ⟨ha,hb⟩ := hh
  exact ⟨of_decide_eq_true ha,fun j hj =>
    of_decide_eq_true (List.all_eq_true.mp hb j (List.mem_range.mpr hj))⟩

theorem many_budget_le (p : Nat) (hi : i≤30) (hj : j≤i) :
    manyBudget p j≤manyBudget p i := by
  by_cases he : j=i
  · exact he ▸ Nat.le_refl _
  have := (many_budget p hi).2 j (by omega)
  omega

theorem many_budget_cost (p : Nat) (hi : i≤30) (hj : j<i) :
    (i-j)*manyWeight p i j≤manyBudget p i-manyBudget p j := by
  have := (many_budget p hi).2 j hj
  omega

end A211384Rounding
#print axioms A211384Rounding.many_check
#print axioms A211384Rounding.many_budget
#print axioms A211384Rounding.many_budget_cost
