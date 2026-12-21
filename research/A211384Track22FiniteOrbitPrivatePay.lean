import A211384Track22FiniteOrbitPrivatePower

/-!
# Two maximal sites pay for an arbitrarily supported quotient
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem orbit_private_pay (hq : IsPrime q) (hx : 0<x) (hw : 0<w)
    (hy : 0<y) (hd : y∣z) (hn : y<2^n)
    (hm : ∀ v∈orbitPrivate q z t b y, v∣x ∨ v∣w) :
    cofaceFree q z y∣t*Nat.lcmUpto b^n*Nat.lcm (cofaceFree q z x) (cofaceFree q z w) := by
  have hp := Nat.zero_lt_of_lt hq.large
  let L := Nat.lcm (cofaceFree q z x) (cofaceFree q z w)
  let D := L*(t*a z)
  have hh : a (q*y)∣Nat.lcmUpto b^n*D := by
    apply origin_chain_pay hq hy hn (Nat.dvd_mul_left_of_dvd
      (Nat.dvd_mul_left_of_dvd (divides hd) _) _)
    intro u hu ht
    by_cases h₀ : a (q*u)∣t*a z
    · exact origin_piece_zero hp hu (Nat.dvd_mul_left_of_dvd h₀ _) _
    by_cases h₁ : b<multiplier (q*u)
    · have hv := hm u (Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨ht,hy.ne'⟩,h₁,h₀⟩)
      have h₂ : cofaceFree q z u∣L := by
        rcases hv with hv|hv
        · exact dvd_trans (orbit_code_nested hp hu hx hv) (Nat.dvd_lcm_left ..)
        exact dvd_trans (orbit_code_nested hp hu hw hv) (Nat.dvd_lcm_right ..)
      have h₃ := (residual_spec (positive (Nat.mul_pos hp hu))).mp h₂
      exact origin_piece_zero hp hu (dvd_trans h₃ (Nat.mul_dvd_mul_left _ (Nat.dvd_mul_left ..))) _
    exact dvd_trans (Nat.gcd_dvd_right ..)
      (tie_lcm_dvd (mul_pos_of_step (Nat.mul_pos hp hu)) (by omega))
  apply (residual_spec (positive (Nat.mul_pos hp hy))).mpr
  exact dvd_trans hh (dvd_of_eq (by unfold D L;ac_rfl))

end A211384Rounding
#print axioms A211384Rounding.orbit_private_pay
