import A211384Track22FiniteGreedyOriginAssignBoth

/-!
# The unpaid part of a single multiplier is accounted for by incomparable divisors
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

variable {l : Finset Nat}

theorem origin_gcd_prod (x : Nat) (l : Finset Nat) (D : Nat→Nat) :
    Nat.gcd x (∏ v∈l,D v) ∣ ∏ v∈l,Nat.gcd x (D v) := by
  induction l using Finset.induction_on with
  | empty => simp
  | @insert i l hi ih =>
    rw [Finset.prod_insert hi,Finset.prod_insert hi]
    exact Nat.dvd_trans (gcd_mul_dvd_mul_gcd x (D i) (∏ v∈l,D v))
      (Nat.mul_dvd_mul_left _ ih)

def originOtherCost (z i : Nat) := ∏ u∈originPartners z i,multiplier u

theorem origin_toll_single (hz : 0<z) (hi : 0< i) (hi₀ : i∣z) (hu : u∣z) (hn : ¬i∣u) :
    a u ∣ originOtherCost z i*modulus i := by
  have hu' := Nat.pos_of_dvd_of_pos hu hz
  have hd : Nat.gcd i u∣u := Nat.gcd_dvd_right ..
  have hi' : Nat.gcd i u∣i := Nat.gcd_dvd_left ..
  have hh : Nat.gcd i u< i :=
    Nat.lt_of_le_of_ne (Nat.le_of_dvd hi hi') (fun h=>hn (by rw [h] at hd;exact hd))
  have he : u.divisors \ (Nat.gcd i u).divisors⊆originPartners z i := by
    intro v hv
    obtain ⟨hv,hv'⟩ := Finset.mem_sdiff.mp hv
    have hd' := (Nat.mem_divisors.mp hv).1
    have ht := Nat.dvd_trans hd' hu
    have hn' : ¬i∣v := fun h=>hn (Nat.dvd_trans h hd')
    have hm : ¬v∣i := fun h=>hv' (Nat.mem_divisors.mpr
      ⟨Nat.dvd_gcd h hd',(Nat.gcd_pos_of_pos_left _ hi).ne'⟩)
    by_cases hx : v=z
    · subst v
      exact False.elim (hn' hi₀)
    exact Finset.mem_filter.mpr ⟨Nat.mem_properDivisors.mpr
      ⟨ht,Nat.lt_of_le_of_ne (Nat.le_of_dvd hz ht) hx⟩,hn',hm⟩
  apply Nat.dvd_trans ((residual_spec (positive hu')).mp (origin_mult_interval hu' hd))
  exact Nat.mul_dvd_mul (Finset.prod_dvd_prod_of_subset _ _ _ he)
    ((part_spec ..).mp (Nat.dvd_refl _) _ (Nat.gcd_pos_of_pos_left _ hi) hh hi')

end A211384Rounding
#print axioms A211384Rounding.origin_toll_single
#print axioms A211384Rounding.origin_gcd_prod
