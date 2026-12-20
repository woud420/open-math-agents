import A211384Track22FiniteJointLossHalf

/-!
# Counting levels after fixing the full prime power
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem joint_length_log (hx : 0<x) : jointLength x≤x.log2 := by
  apply (Nat.le_log2 hx.ne').mpr
  rw [joint_length_sum,←Finset.prod_pow_eq_pow_sum]
  apply le_trans _ (Nat.le_of_eq (Nat.prod_primeFactors_pow_factorization hx.ne').symm)
  exact Finset.prod_le_prod' fun _ hr=>Nat.pow_le_pow_left (Nat.mem_primeFactors.mp hr).1.two_le _

theorem joint_length_drops (hi : 0< i) (hl : i<x) (hd : i∣x) :
    jointLength i<jointLength x := by
  have hh := Nat.div_pos hl.le hi
  have ht : 1<x/i := by
    by_contra! he
    have hv := Nat.mul_le_mul_right i he
    rw [Nat.div_mul_cancel hd,Nat.one_mul] at hv
    omega
  have hm := joint_length_mul hh hi
  rw [Nat.div_mul_cancel hd] at hm
  have := joint_length_pos ht
  omega

theorem joint_length_full (hp : IsPrime p) (hi : CornerIndex z i) (hh : ¬p∣z/i) :
    z.factorization p≤jointLength i := by
  have h₀ := Nat.zero_lt_of_lt hi.2.1
  have h₁ := (prime_iff.mp hp).pow_dvd_iff_le_factorization (k:=z.factorization p) h₀.ne'
  have h₂ := (prime_iff.mp hp).pow_dvd_iff_le_factorization (k:=z.factorization p) hi.1.ne'
  apply le_trans (h₂.mp (tie_row_power hp hi.2.2 hh (h₁.mpr (Nat.le_refl _))))
  rw [←Nat.primeFactorsList_count_eq]
  exact List.count_le_length

theorem joint_essential_step (hp : IsPrime p) (hi : CornerIndex z i) (hn : ¬a (p*i)∣a z) :
    multiplier (p*i)∣jointStepLcm p z := by
  exact Finset.dvd_lcm (f:=fun i=>multiplier (p*i)) (Finset.mem_filter.mpr
    ⟨Nat.mem_divisors.mpr ⟨hi.2.2,(Nat.zero_lt_of_lt hi.2.1).ne'⟩,hi.2.1,(hi.exact hp hn).1⟩)

end A211384Rounding
#print axioms A211384Rounding.joint_length_log
#print axioms A211384Rounding.joint_length_drops
#print axioms A211384Rounding.joint_length_full
#print axioms A211384Rounding.joint_essential_step
