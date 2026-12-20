import A211384Track22FiniteGreedyOriginIncomparable

/-!
# Each row is paid from the corresponding exceptional factor after the same cancellation
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

variable {l : Finset Nat}

theorem origin_foot_factor (hp : 1<p) (hq : 0<q) (hz : 0<z) (hi : CornerIndex z i) :
    originFoot p q z i∣tieAt p z i := by
  have hp' := Nat.zero_lt_of_lt hp
  have h₁ := positive (Nat.mul_pos hp' hi.1)
  have h₂ := positive (Nat.mul_pos hq hz)
  have ht := in_modulus hp (Nat.mul_pos hq hz)
  rw [←Nat.mul_assoc p] at ht
  have hv : originFoot p q z i∣cornerRaw p q z i z := by
    rw [originFoot]
    split
    · exact origin_raw_mono hp' hq hi.1 hi.1 hi.1 hz (Nat.dvd_refl _) hi.2.2
    exact Nat.dvd_refl _
  apply Nat.dvd_trans hv
  rw [tieAt,←residual_scale h₁ h₂]
  exact corner_restrict (Nat.mul_pos h₁ h₂) (Nat.mul_pos h₁ h₂)
    (Nat.dvd_refl _) (Nat.mul_dvd_mul_left _ ht)

def originTerm (p z d i : Nat) := residual (tieAt p z i) d

theorem origin_term_pos (hp : 0<p) (hi : 0< i) :
    0<originTerm p z d i := Nat.pos_of_dvd_of_pos (residual_dvd ..) (tie_at_pos hp hi)

theorem origin_term_quot (hp : 0<p) (hi : CornerIndex z i) :
    originTerm p z d i∣Q p i := by
  apply Nat.dvd_trans (residual_dvd ..)
  apply (residual_spec (positive (Nat.mul_pos hp hi.1))).mpr
  rw [←quot p i]
  exact Nat.mul_dvd_mul_left _ (divides hi.2.2)

theorem origin_term_prod (hp : 1<p) (hq : 0<q) (hz : 0<z)
    (hl : ∀ i∈l,CornerIndex z i) :
    originFloor p q z d l∣∏ i∈l,originTerm p z d i := by
  have hp' := Nat.zero_lt_of_lt hp
  apply Finset.lcm_dvd
  intro i hi
  have hv := hl i hi
  exact Nat.dvd_trans (corner_strip_pair (tie_at_pos hp' hv.1)
    (origin_foot_pos hp' hq hz hv.1) (origin_foot_factor hp hq hz hv))
    (Finset.dvd_prod_of_mem (originTerm p z d) hi)

end A211384Rounding
#print axioms A211384Rounding.origin_foot_factor
#print axioms A211384Rounding.origin_term_pos
#print axioms A211384Rounding.origin_term_quot
#print axioms A211384Rounding.origin_term_prod
