import A211384Track22FiniteGreedyOriginBranch

/-!
# Charging the stripped multiplier allowance once per proper divisor level
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

variable {D : Nat→Nat}

theorem OriginStrip.bounds (h : OriginStrip D b) (hi : 0< i) :
    originBranch D i∣a i ∧ a i∣originBranch D i*b^(i.log2+1) := by
  induction i using Nat.strong_induction_on with
  | h i ih =>
    have h₁ : originBranchMod D i∣modulus i := by
      apply (origin_branch_spec hi).mpr
      exact fun u hu hl hd=>Nat.dvd_trans (ih u hl hu).1
        ((part_spec ..).mp (Nat.dvd_refl _) _ hu hl hd)
    have h₂ : modulus i∣originBranchMod D i*b^i.log2 := by
      apply (part_spec ..).mpr
      intro u hu hl hd
      exact Nat.dvd_trans (ih u hl hu).2 (Nat.mul_dvd_mul
        ((origin_branch_spec hi).mp (Nat.dvd_refl _) _ hu hl hd)
        (pow_dvd_pow _ (tie_log_drop hu hl hd)))
    rw [←multiplier_eq hi,←origin_branch_mul,Nat.pow_succ]
    refine ⟨Nat.mul_dvd_mul (h i hi).1 h₁,?_⟩
    convert Nat.mul_dvd_mul (h i hi).2 h₂ using 1;ac_rfl

theorem OriginStrip.term (h : OriginStrip D b) (hi : 0< i) : 0<originBranch D i :=
  Nat.pos_of_dvd_of_pos (h.bounds hi).1 (positive hi)

theorem OriginStrip.modulus (h : OriginStrip D b) (hi : 0< i) : 0<originBranchMod D i := by
  apply Nat.pos_of_mul_pos_left (a:=D i)
  rw [origin_branch_mul]
  exact h.term hi

theorem origin_branch_interval (D : Nat→Nat) (hi : 0< i) (hd : x∣i) :
    originBranch D i ∣ (∏ j∈i.divisors \ x.divisors,D j)*originBranch D x := by
  induction i using Nat.strong_induction_on generalizing x with
  | h i ih =>
    have hx := Nat.pos_of_dvd_of_pos hd hi
    by_cases he : i∣x
    · exact Nat.dvd_mul_left_of_dvd (origin_branch_divides hx he D) _
    rw [←Nat.insert_self_properDivisors hi.ne',
      Finset.insert_sdiff_of_notMem _ (by exact fun h=>he (Nat.mem_divisors.mp h).1),Finset.prod_insert
        (fun h=>Nat.self_notMem_properDivisors (Finset.mem_sdiff.mp h).1),Nat.mul_assoc,←origin_branch_mul D i]
    apply Nat.mul_dvd_mul_left
    apply (origin_branch_spec hi).mpr
    intro u hu hl hm
    have hr : u.divisors \ (Nat.gcd x u).divisors⊆i.properDivisors \ x.divisors := by
      intro j hj
      obtain ⟨hj,hn⟩ := Finset.mem_sdiff.mp hj
      have hd' := (Nat.mem_divisors.mp hj).1
      refine Finset.mem_sdiff.mpr ⟨Nat.mem_properDivisors.mpr ⟨Nat.dvd_trans hd' hm,
        lt_of_le_of_lt (Nat.le_of_dvd hu hd') hl⟩,?_⟩
      exact fun hh=>hn (Nat.mem_divisors.mpr ⟨Nat.dvd_gcd (Nat.mem_divisors.mp hh).1 hd',
        (Nat.gcd_pos_of_pos_left _ hx).ne'⟩)
    exact Nat.dvd_trans (ih u hl hu (Nat.gcd_dvd_right x u))
      (Nat.mul_dvd_mul (Finset.prod_dvd_prod_of_subset _ _ _ hr)
        (origin_branch_divides hx (Nat.gcd_dvd_left ..) D))

end A211384Rounding
#print axioms A211384Rounding.OriginStrip.bounds
#print axioms A211384Rounding.origin_branch_interval
