import A211384Track22FiniteGreedyOriginWideDebtRange

/-!
# A maximizing multiplier chain outside an arbitrary lower divisor
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem origin_line_outer (hn : 0<n) (t : Nat) (x : Nat) :
    ∃ S : Finset Nat,S⊆n.divisors \ x.divisors ∧ OriginLine S ∧
      (residual (a n) (a x)).factorization t≤∑ d∈S,(multiplier d).factorization t := by
  by_cases hx : x=0
  · subst x
    have ha : residual (a n) (a 0)∣1 := (residual_spec (positive hn)).mpr
      (by rw [Nat.one_mul];exact divides (dvd_zero n))
    refine ⟨∅,Finset.empty_subset _,fun _ h=>False.elim (Finset.notMem_empty _ h),?_⟩
    rw [Nat.eq_one_of_dvd_one ha]
    simp
  have hx' := Nat.pos_of_ne_zero hx
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hd : n∣x
    · refine ⟨∅,Finset.empty_subset _,fun _ h=>False.elim (Finset.notMem_empty _ h),?_⟩
      rw [joint_value_residual (positive hn) (positive hx'),Nat.sub_eq_zero_of_le
        (joint_value_dvd (positive hn) (positive hx') (divides hd) t)]
      exact Nat.zero_le _
    have he : n∈n.divisors \ x.divisors := Finset.mem_sdiff.mpr
      ⟨Nat.mem_divisors.mpr ⟨Nat.dvd_refl _,hn.ne'⟩,fun h=>hd (Nat.mem_divisors.mp h).1⟩
    by_cases hv : 0<(modulus n).factorization t
    · obtain ⟨u,hu,hl,hd',ht⟩ := origin_line_parent hn t hv
      obtain ⟨S,hS,hL,h₁⟩ := ih u hl hu
      have h₂ {d} (h : d∈S) := (Nat.mem_divisors.mp (Finset.mem_sdiff.mp (hS h)).1).1
      have h₃ : n∉S := fun h=>Nat.not_le_of_gt hl (Nat.le_of_dvd hu (h₂ h))
      refine ⟨insert n S,?_,?_,?_⟩
      · intro d h
        rcases Finset.mem_insert.mp h with rfl|h
        · exact he
        exact Finset.mem_sdiff.mpr ⟨Nat.mem_divisors.mpr ⟨Nat.dvd_trans (h₂ h) hd',hn.ne'⟩,
          (Finset.mem_sdiff.mp (hS h)).2⟩
      · intro i hi j hj
        rcases Finset.mem_insert.mp hi with rfl|hi'
        · rcases Finset.mem_insert.mp hj with rfl|hj
          · exact .inl (Nat.dvd_refl _)
          exact .inr (Nat.dvd_trans (h₂ hj) hd')
        rcases Finset.mem_insert.mp hj with rfl|hj
        · exact .inl (Nat.dvd_trans (h₂ hi') hd')
        exact hL _ hi' _ hj
      rw [Finset.sum_insert h₃,joint_value_residual (positive hn) (positive hx'),
        ←multiplier_eq hn,origin_value_mul (mul_pos_of_step hn) (modulus_pos _)]
      rw [joint_value_residual (positive hu) (positive hx')] at h₁
      omega
    refine ⟨{n},Finset.singleton_subset_iff.mpr he,?_,?_⟩
    · intro i hi j hj
      rw [Finset.mem_singleton.mp hi,Finset.mem_singleton.mp hj]
      exact .inl (Nat.dvd_refl _)
    rw [Finset.sum_singleton,joint_value_residual (positive hn) (positive hx'),
      ←multiplier_eq hn,origin_value_mul (mul_pos_of_step hn) (modulus_pos _)]
    omega

end A211384Rounding
#print axioms A211384Rounding.origin_line_outer
