import A211384Track22FiniteGreedyOriginOutsidePairs

/-!
# Charging all suppressed factors once along each side of a fixed cut
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

variable {D : Nat→Nat}

theorem OriginStrip.outside_base (h : OriginStrip D b) (hp : 0<p)
    (hz : 0<z) (hi : i∈originCaps p z) :
    originOutside p z p i∣(∏ u∈originOutsideBase p z i,D u)*originBranchSpan b p z := by
  have hi' := Nat.mul_pos hp ((origin_caps_iff hz).mp hi).1.1.1
  rw [originOutside,residual_spec (origin_caps_lcm_pos hz p hp)]
  apply Finset.lcm_dvd
  intro j hj
  by_cases he : j=i
  · subst j
    exact Nat.dvd_mul_left ..
  have hv := ((origin_caps_iff hz).mp hj).1.1
  have hx := Nat.mul_pos hp hv.1
  have ht : (p*j).divisors \ (Nat.gcd (p*j) (p*i)).divisors⊆originOutsideBase p z i := by
    intro u hu
    obtain ⟨hu,hn⟩ := Finset.mem_sdiff.mp hu
    apply Finset.mem_biUnion.mpr
    refine ⟨j,Finset.mem_erase.mpr ⟨he,hj⟩,Finset.mem_sdiff.mpr ⟨hu,?_⟩⟩
    exact fun h=>hn (Nat.mem_divisors.mpr ⟨Nat.dvd_gcd (Nat.mem_divisors.mp hu).1
      (Nat.mem_divisors.mp h).1,(Nat.gcd_pos_of_pos_left _ hx).ne'⟩)
  apply Nat.dvd_trans (h.bounds hx).2
  rw [Nat.mul_right_comm]
  apply Nat.mul_dvd_mul
  · apply Nat.dvd_trans (origin_branch_interval D hx (Nat.gcd_dvd_left ..))
    exact Nat.mul_dvd_mul (Finset.prod_dvd_prod_of_subset _ _ _ ht)
      (Nat.dvd_trans (origin_branch_divides hi' (Nat.gcd_dvd_right ..) D) (h.bounds hi').1)
  exact pow_dvd_pow _ (Nat.add_le_add_right
    (tie_log_drop hx (Nat.mul_lt_mul_of_pos_left hv.2.1 hp)
      (Nat.mul_dvd_mul_left _ hv.2.2)).le _)

theorem OriginStrip.outside_top (h : OriginStrip D b) (hp : 0<p)
    (hz : 0<z) (hi : i∈originCaps p z) :
    Q p (p*i)∣(∏ v∈originOutsideTop p i,D v)*originBranchSpan b (p*p) z := by
  have hv := ((origin_caps_iff hz).mp hi).1.1
  have ht := Nat.mul_pos hp hp
  have hx := Nat.mul_pos ht hv.1
  have hi' := Nat.mul_pos hp hv.1
  apply Nat.dvd_of_mul_dvd_mul_right (positive hi')
  rw [quot,←Nat.mul_assoc p,Nat.mul_right_comm _ (originBranchSpan ..)]
  apply Nat.dvd_trans (h.bounds hx).2
  apply Nat.mul_dvd_mul
  · have hd : p*i∣p*p*i := by rw [Nat.mul_assoc];exact Nat.dvd_mul_left ..
    exact Nat.dvd_trans (origin_branch_interval D hx hd)
      (Nat.mul_dvd_mul_left _ (h.bounds hi').1)
  exact pow_dvd_pow _ (Nat.add_le_add_right
    (tie_log_drop hx (Nat.mul_lt_mul_of_pos_left hv.2.1 ht)
      (Nat.mul_dvd_mul_left _ hv.2.2)).le _)

end A211384Rounding
#print axioms A211384Rounding.OriginStrip.outside_base
#print axioms A211384Rounding.OriginStrip.outside_top
