import A211384Track22FiniteGreedyOriginRaw

/-!
# Bounding the recurrence by retained raw steps and one small factor per level
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

def originRawClean (b i : Nat) := ∏ j∈i.divisors,originRaw b j
def originRawTrunk (b i : Nat) := ∏ j∈i.properDivisors,originRaw b j

theorem origin_raw_clean_pos (i b : Nat) : 0<originRawClean b i := by
  apply Finset.prod_pos
  intro j _
  exact origin_raw_pos ..

theorem origin_raw_clean_eq (hi : 0< i) (b : Nat) :
    originRawClean b i = originRaw b i * originRawTrunk b i := by
  rw [originRawClean,←Nat.insert_self_properDivisors hi.ne',Finset.prod_insert Nat.self_notMem_properDivisors]
  rfl

theorem origin_raw_clean_sub (hi : 0< i) (hj : j∣i) (hl : j< i) (b : Nat) :
    originRawClean b j∣originRawTrunk b i := by
  apply Finset.prod_dvd_prod_of_subset
  intro u hu
  have hd := (Nat.mem_divisors.mp hu).1
  exact Nat.mem_properDivisors.mpr ⟨Nat.dvd_trans hd hj,
    lt_of_le_of_lt (Nat.le_of_dvd (Nat.pos_of_dvd_of_pos hj hi) hd) hl⟩

theorem origin_raw_clean_above (hi : 0< i) (b : Nat) :
    modulus i ∣ originRawTrunk b i * Nat.lcmUpto b^i.log2 ∧
    a i ∣ originRawClean b i * Nat.lcmUpto b^(i.log2+1) := by
  induction i using Nat.strong_induction_on with
  | h i ih =>
    have h₁ : modulus i∣originRawTrunk b i*Nat.lcmUpto b^i.log2 := by
      apply (part_spec ..).mpr
      intro u hu hl hd
      exact Nat.dvd_trans (ih u hl hu).2 (Nat.mul_dvd_mul (origin_raw_clean_sub hi hd hl b)
        (pow_dvd_pow _ (tie_log_drop hu hl hd)))
    have h₂ : multiplier i∣originRaw b i*Nat.lcmUpto b :=
      (origin_raw_step hi b).2
    refine ⟨h₁,?_⟩
    rw [←multiplier_eq hi,origin_raw_clean_eq hi,Nat.pow_succ,
      show originRaw b i * originRawTrunk b i * (Nat.lcmUpto b^i.log2*Nat.lcmUpto b)=
        (originRaw b i*Nat.lcmUpto b)*(originRawTrunk b i*Nat.lcmUpto b^i.log2) by ac_rfl]
    exact Nat.mul_dvd_mul h₂ h₁

end A211384Rounding
#print axioms A211384Rounding.origin_raw_clean_above
