import A211384Track22FiniteJointLossEntire

/-!
# Multiplying the portions from all prime bases into one large common factor
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

def jointStepLcm (p z : Nat) :=
  (z.divisors.filter (fun i=>i<z ∧ ¬p∣z/i)).lcm (fun i=>multiplier (p*i))

theorem CornerSupply.step_dvd (h : CornerSupply p z b t i) :
    t∣jointStepLcm p z := by
  have hi := h.1
  exact Nat.dvd_trans h.2.2.2.2.1 (Finset.dvd_lcm (f:=fun i=>multiplier (p*i))
    (Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hi.2.2,(Nat.zero_lt_of_lt hi.2.1).ne'⟩,
      hi.2.1,h.2.2.1⟩))

theorem joint_step_pos (hp : 0<p) : 0<jointStepLcm p z := by
  unfold jointStepLcm
  apply Nat.pos_of_dvd_of_pos (Finset.lcm_dvd fun _ hi=>Finset.dvd_prod_of_mem _ hi)
  apply Finset.prod_pos
  intro i hi
  exact mul_pos_of_step (Nat.mul_pos hp (Nat.pos_of_mem_divisors (Finset.mem_filter.mp hi).1))

theorem joint_factor_compose (hx : 0<x) (hy : 0<y)
    (he : ∀ t∈x.primeFactors,∃ n,t^n∣y ∧ x.factorization t≤d*n) :
    x∣y^d := by
  apply (Nat.factorization_le_iff_dvd hx.ne' (Nat.pow_pos hy).ne').mp
  intro t
  rw [joint_value_pow]
  by_cases ht : t∈x.primeFactors
  · obtain ⟨n,hd,hl⟩ := he t ht
    exact le_trans hl (Nat.mul_le_mul_left _
      (((Nat.mem_primeFactors.mp ht).1.pow_dvd_iff_le_factorization hy.ne').mp hd))
  have he' : x.factorization t=0 := by
    rw [←Nat.primeFactorsList_count_eq]
    exact List.count_eq_zero_of_not_mem (fun h=>ht (List.mem_toFinset.mpr h))
  rw [he']
  omega

end A211384Rounding
#print axioms A211384Rounding.CornerSupply.step_dvd
#print axioms A211384Rounding.joint_step_pos
#print axioms A211384Rounding.joint_factor_compose
