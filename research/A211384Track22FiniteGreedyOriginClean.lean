import A211384Track22FiniteGreedyOriginForkResult

/-!
# Removing a common allowance costs only one factor per level in a divisor chain
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

def originPure (b i : Nat) := residual (multiplier i) b
def originClean (b i : Nat) := ∏ j∈i.divisors,originPure b j
def originTrunk (b i : Nat) := ∏ j∈i.properDivisors,originPure b j

theorem origin_pure_pos (hi : 0< i) (b : Nat) : 0<originPure b i := by
  have hh := mul_pos_of_step hi
  exact Nat.div_pos (Nat.le_of_dvd hh (Nat.gcd_dvd_left _ _)) (Nat.gcd_pos_of_pos_left _ hh)

theorem origin_clean_pos (i b : Nat) : 0<originClean b i := by
  apply Finset.prod_pos
  intro j hj
  obtain ⟨hd,hp⟩ := Nat.mem_divisors.mp hj
  exact origin_pure_pos (Nat.pos_of_dvd_of_pos hd (Nat.pos_of_ne_zero hp)) _

theorem origin_clean_eq (hi : 0< i) (b : Nat) :
    originClean b i = originPure b i * originTrunk b i := by
  rw [originClean,←Nat.insert_self_properDivisors hi.ne',Finset.prod_insert Nat.self_notMem_properDivisors]
  rfl

theorem origin_clean_sub (hi : 0< i) (hj : j∣i) (hl : j< i) (b : Nat) :
    originClean b j∣originTrunk b i := by
  apply Finset.prod_dvd_prod_of_subset
  intro u hu
  have hd := (Nat.mem_divisors.mp hu).1
  exact Nat.mem_properDivisors.mpr ⟨Nat.dvd_trans hd hj,
    lt_of_le_of_lt (Nat.le_of_dvd (Nat.pos_of_dvd_of_pos hj hi) hd) hl⟩

theorem origin_clean_above (hi : 0< i) (b : Nat) :
    modulus i ∣ originTrunk b i * b^i.log2 ∧
    a i ∣ originClean b i * b^(i.log2+1) := by
  induction i using Nat.strong_induction_on with
  | h i ih =>
    have h₁ : modulus i∣originTrunk b i*b^i.log2 := by
      apply (part_spec ..).mpr
      intro u hu hl hd
      exact Nat.dvd_trans (ih u hl hu).2 (Nat.mul_dvd_mul (origin_clean_sub hi hd hl b)
        (pow_dvd_pow _ (tie_log_drop hu hl hd)))
    have h₂ : multiplier i∣originPure b i*b :=
      (residual_spec (mul_pos_of_step hi)).mp (Nat.dvd_refl _)
    refine ⟨h₁,?_⟩
    rw [←multiplier_eq hi,origin_clean_eq hi,Nat.pow_succ,
      show originPure b i * originTrunk b i * (b^i.log2*b)=
        (originPure b i*b)*(originTrunk b i*b^i.log2) by ac_rfl]
    exact Nat.mul_dvd_mul h₂ h₁

end A211384Rounding
#print axioms A211384Rounding.origin_clean_above
