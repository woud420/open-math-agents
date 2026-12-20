import A211384Track22FiniteGreedyOriginJointLoop

/-!
# The square of the greedy modulus only requires squares of the old terms
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem origin_mod_pow (hp : IsPrime p) (hi : 0< i) (ha : a i^2∣v)
    (hd : ∀ j,0<j → j< i → j∣i → a (p*j)^2∣v) :
    modulus (p*i)^2∣v := by
  let l := i.properDivisors
  let f := fun j=>a (p*j)
  have hu : ∀ j∈l,f j^2∣v := by
    intro j hj
    obtain ⟨hj,hl,hh⟩ := (corner_row_iff hi).mp hj
    exact hd j hj hl hh
  have hf : ∀ e : Finset Nat, e⊆l → e.lcm f^2∣v := by
    intro e
    induction e using Finset.induction with
    | empty => simp
    | @insert j e hj ih =>
      intro he
      rw [Finset.lcm_insert]
      change (Nat.lcm (f j) (e.lcm f))^2∣v
      rw [←Nat.pow_lcm_pow]
      exact Nat.lcm_dvd (hu j (he (Finset.mem_insert_self ..)))
        (ih (Finset.Subset.trans (Finset.subset_insert ..) he))
  have hh : modulus (p*i)∣Nat.lcm (a i) (l.lcm f) := by
    refine tie_fund_mod hp hi (Nat.dvd_lcm_left ..) ?_
    intro j hj hl he
    exact Nat.dvd_trans (Finset.dvd_lcm (f:=f)
      ((corner_row_iff hi).mpr ⟨hj,hl,he⟩)) (Nat.dvd_lcm_right ..)
  apply Nat.dvd_trans (pow_dvd_pow_of_dvd hh 2)
  rw [←Nat.pow_lcm_pow]
  exact Nat.lcm_dvd ha (hf l (Finset.Subset.refl _))

theorem origin_square_dvd (hd : x∣y^2) (he : x∣u) :
    x∣(Nat.gcd u y)^2 := by
  rw [←Nat.pow_gcd_pow]
  exact Nat.dvd_gcd (Nat.dvd_trans he (by rw [Nat.pow_two];exact Nat.dvd_mul_right ..)) hd

end A211384Rounding
#print axioms A211384Rounding.origin_mod_pow
#print axioms A211384Rounding.origin_square_dvd
