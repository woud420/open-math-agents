import A211384Track22FiniteGreedyOriginReverseResult

/-!
# The exact cumulative discrepancy between the multiplier product and the lcm recurrence
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

def originMult (i : Nat) := ∏ j∈i.divisors,multiplier j
def originMultTrunk (i : Nat) := ∏ j∈i.properDivisors,multiplier j
def originDebt (i : Nat) := originMult i / a i

theorem origin_mult_pos (i : Nat) : 0<originMult i := by
  apply Finset.prod_pos
  intro j hj
  obtain ⟨hd,hp⟩ := Nat.mem_divisors.mp hj
  exact mul_pos_of_step (Nat.pos_of_dvd_of_pos hd (Nat.pos_of_ne_zero hp))

theorem origin_mult_decomp (hi : 0< i) : originMult i=multiplier i*originMultTrunk i := by
  rw [originMult,←Nat.insert_self_properDivisors hi.ne',
    Finset.prod_insert Nat.self_notMem_properDivisors]
  rfl

theorem origin_mult_cover (hi : 0< i) : a i∣originMult i := by
  have hh := (origin_clean_above hi 1).2
  simpa [originClean,originPure,residual,originMult] using hh

theorem origin_debt_eq (hi : 0< i) : originDebt i*a i=originMult i :=
  Nat.div_mul_cancel (origin_mult_cover hi)

theorem origin_debt_pos (hi : 0< i) : 0<originDebt i :=
  Nat.pos_of_mul_pos_right (by rw [origin_debt_eq hi];exact origin_mult_pos _)

theorem origin_debt_trunk (hi : 0< i) : originDebt i*modulus i=originMultTrunk i := by
  apply Nat.eq_of_mul_eq_mul_left (mul_pos_of_step hi)
  rw [Nat.mul_left_comm,multiplier_eq hi,origin_debt_eq hi,origin_mult_decomp hi]

theorem origin_mult_interval (hi : 0< i) (hd : x∣i) :
    residual (a i) (a x) ∣ ∏ j∈i.divisors \ x.divisors,multiplier j := by
  induction i using Nat.strong_induction_on generalizing x with
  | h i ih =>
    have hx := Nat.pos_of_dvd_of_pos hd hi
    by_cases he : i∣x
    · have hh : a i∣a x := divides he
      exact Nat.dvd_trans ((residual_spec (positive hi)).mpr (by rw [Nat.one_mul];exact hh)) (one_dvd _)
    have hv : ∀ u,0<u → u< i → u∣i → a u∣(∏ j∈i.properDivisors \ x.divisors,multiplier j)*a x := by
      intro u hu hl hm
      let y := Nat.gcd x u
      have hy : y∣u := Nat.gcd_dvd_right ..
      have hr : u.divisors \ y.divisors⊆i.properDivisors \ x.divisors := by
        intro j hj
        obtain ⟨hj,hn⟩ := Finset.mem_sdiff.mp hj
        have hd' := (Nat.mem_divisors.mp hj).1
        refine Finset.mem_sdiff.mpr ⟨Nat.mem_properDivisors.mpr ⟨Nat.dvd_trans hd' hm,
          lt_of_le_of_lt (Nat.le_of_dvd hu hd') hl⟩,?_⟩
        intro hh
        exact hn (Nat.mem_divisors.mpr ⟨Nat.dvd_gcd (Nat.mem_divisors.mp hh).1 hd',
          (Nat.gcd_pos_of_pos_left _ hx).ne'⟩)
      exact Nat.dvd_trans ((residual_spec (positive hu)).mp (ih u hl hu hy))
        (Nat.mul_dvd_mul (Finset.prod_dvd_prod_of_subset _ _ _ hr) (divides (Nat.gcd_dvd_left ..)))
    rw [residual_spec (positive hi),←Nat.insert_self_properDivisors hi.ne',
      Finset.insert_sdiff_of_notMem _ (by exact fun h=>he (Nat.mem_divisors.mp h).1),Finset.prod_insert
        (fun h=>Nat.self_notMem_properDivisors (Finset.mem_sdiff.mp h).1),Nat.mul_assoc,←multiplier_eq hi]
    exact Nat.mul_dvd_mul_left _ ((part_spec ..).mpr hv)

end A211384Rounding
#print axioms A211384Rounding.origin_mult_interval
#print axioms A211384Rounding.origin_debt_trunk
