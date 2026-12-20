import A211384Track22FiniteTieParent

/-!
# A telescoping numerical bound for the product of odd deletion quotients
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

def tieRoots (x : Nat) := (tieOddSet x).filter (fun r=>tieStart r)
def tieRest (x : Nat) := (tieOddSet x).filter (fun r=>¬tieStart r)

theorem tie_odd_index (hr : r∈tieOddSet x) : 3≤r ∧ 0<x/r := by
  obtain ⟨hl,hr⟩ := Finset.mem_filter.mp hr
  have := Finset.mem_range.mp hl
  exact ⟨by omega,Nat.div_pos (by omega) (by omega)⟩

theorem tie_parent_terms (hr : r∈tieRest x) :
    a (2*(x/r))≤a (x/tieParent r) := by
  obtain ⟨hr,hh⟩ := Finset.mem_filter.mp hr
  obtain ⟨hp,hk,_⟩ := tie_parent_bounds hr hh
  have := (tie_odd_index hp).1
  apply term_mono
  apply (Nat.le_div_iff_mul_le (by omega)).mpr
  rw [Nat.mul_right_comm]
  exact Nat.le_trans (Nat.mul_le_mul_right _ hk) (Nat.mul_div_le ..)

theorem tie_parent_prod (x : Nat) :
    (∏ r∈tieRest x, a (2*(x/r))) ≤ ∏ r∈tieOddSet x, a (x/r) := by
  have he : Set.InjOn tieParent (tieRest x) := by
    intro r hr s hs hh
    obtain ⟨hr,hr'⟩ := Finset.mem_filter.mp hr
    obtain ⟨hs,hs'⟩ := Finset.mem_filter.mp hs
    exact tie_parent_unique hr hr' hs hs' hh
  have hh : (tieRest x).image tieParent ⊆ tieOddSet x := by
    intro r hr
    obtain ⟨s,hs,rfl⟩ := Finset.mem_image.mp hr
    obtain ⟨hs,hh⟩ := Finset.mem_filter.mp hs
    exact (tie_parent_bounds hs hh).1
  apply Nat.le_trans (Finset.prod_le_prod' (fun _ hr=>tie_parent_terms hr))
  rw [←Finset.prod_image (f:=fun r=>a (x/r)) he]
  exact Finset.prod_le_prod_of_subset_of_one_le' hh (fun _ hr _=>positive (tie_odd_index hr).2)

theorem tie_parent_fee (x : Nat) :
    (∏ r∈tieOddSet x, Q 2 (x/r)) ≤ ∏ r∈tieRoots x, a (2*(x/r)) := by
  apply Nat.le_of_mul_le_mul_right _
    (Finset.prod_pos (s:=tieOddSet x) (f:=fun r=>a (x/r))
      (fun _ hr=>positive (tie_odd_index hr).2))
  rw [←Finset.prod_mul_distrib]
  simp_rw [quot]
  rw [←Finset.prod_filter_mul_prod_filter_not _ (fun r=>tieStart r)]
  exact Nat.mul_le_mul_left _ (tie_parent_prod x)

end A211384Rounding
#print axioms A211384Rounding.tie_odd_index
#print axioms A211384Rounding.tie_parent_terms
#print axioms A211384Rounding.tie_parent_prod
#print axioms A211384Rounding.tie_parent_fee
