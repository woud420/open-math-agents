import A211384Track22FiniteGreedyOriginWideManyShare

/-!
# A valuation maximizing chain of earlier multiplier indices
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

def OriginLine (S : Finset Nat) :=
  ∀ i∈S,∀ j∈S,i∣j ∨ j∣i

theorem origin_line_parent (hn : 0<n) (t : Nat) (hv : 0<(modulus n).factorization t) :
    ∃ u,0<u ∧ u<n ∧ u∣n ∧ (modulus n).factorization t≤(a u).factorization t := by
  by_contra! hh
  have he := origin_modulus_bound (k:=(modulus n).factorization t-1) (t:=t) hn
    (fun u hu hl hd=>Nat.le_sub_one_of_lt (hh u hu hl hd))
  omega

theorem origin_line_branch (hn : 0<n) (t : Nat) :
    ∃ S : Finset Nat,S⊆n.properDivisors ∧ OriginLine S ∧
      (modulus n).factorization t≤∑ d∈S,(multiplier d).factorization t := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hv : 0<(modulus n).factorization t
    · obtain ⟨u,hu,hl,hd,he⟩ := origin_line_parent hn t hv
      obtain ⟨S,hS,hL,h₁⟩ := ih u hl hu
      have h₂ {d} (h : d∈S) := Nat.mem_properDivisors.mp (hS h)
      have h₃ : u∉S := fun h=>Nat.lt_irrefl _ (h₂ h).2
      refine ⟨insert u S,?_,?_,?_⟩
      · intro d h
        rcases Finset.mem_insert.mp h with rfl|h
        · exact Nat.mem_properDivisors.mpr ⟨hd,hl⟩
        exact Nat.mem_properDivisors.mpr ⟨Nat.dvd_trans (h₂ h).1 hd,lt_trans (h₂ h).2 hl⟩
      · intro i hi j hj
        rcases Finset.mem_insert.mp hi with rfl|hi'
        · rcases Finset.mem_insert.mp hj with rfl|hj
          · exact .inl (Nat.dvd_refl _)
          exact .inr (h₂ hj).1
        rcases Finset.mem_insert.mp hj with rfl|hj
        · exact .inl (h₂ hi').1
        exact hL _ hi' _ hj
      rw [Finset.sum_insert h₃]
      rw [←multiplier_eq hu,origin_value_mul (mul_pos_of_step hu) (modulus_pos _)] at he
      exact le_trans he (Nat.add_le_add_left h₁ _)
    exact ⟨∅,Finset.empty_subset _,fun _ h=>False.elim (Finset.notMem_empty _ h),
      le_trans (Nat.le_of_not_lt hv) (Nat.zero_le _)⟩

end A211384Rounding
#print axioms A211384Rounding.origin_line_parent
#print axioms A211384Rounding.origin_line_branch
