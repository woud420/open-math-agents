import A211384Track22FiniteOrbitCenterJoint

/-!
# A common divisor holding almost the entire quotient on repeated sides
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

variable {l : Finset Nat}

theorem orbit_center_union (hp : 0<p) (hz : 0<z) (hd : ∀ r∈l,r∣z) :
    Q p z≤orbitCommon p z l*(∏ r∈l,Q r (p*(z/r))) := by
  have h₁ := orbit_center_lcm hp hz hd
  have h₂ := Nat.pos_of_dvd_of_pos
    (Finset.lcm_dvd (s:=l) (f:=fun r=>faceTrim p z (z/r))
      (fun r hr=>Nat.dvd_trans (Nat.dvd_mul_right _ (cofaceFree p z (z/r)))
        (dvd_of_eq (face_trim_mul hp hz (Nat.div_dvd_of_dvd (hd r hr)))))) (q_pos hp hz)
  have hv := Nat.le_of_dvd h₂ (Nat.gcd_dvd_right (Q p z) _)
  have hl := Nat.mul_le_mul_left (orbitCommon p z l) (le_trans hv h₁)
  rwa [orbitCommon,residual_mul] at hl

theorem Peak.orbit_center_total (h : Peak p q z)
    (hl : ∀ r∈l, ¬2∣r ∧ r∣z) (hk : 0<k) (hq : (∏ r∈l,r)^k<q) :
    Q p z^k<orbitCommon p z l^k*Q q z := by
  have hp := Nat.zero_lt_of_lt h.pair.left.large
  have hz := Nat.zero_lt_of_lt h.base
  have hv := orbit_center_union (l:=l) hp hz (fun r hr=>(hl r hr).2)
  have h₁ := Nat.pow_le_pow_left hv k
  rw [Nat.mul_pow] at h₁
  exact lt_of_le_of_lt h₁ (Nat.mul_lt_mul_of_pos_left (h.orbit_center_joint hl hk hq)
    (Nat.pow_pos (Nat.pos_of_mul_pos_right (lt_of_lt_of_le (q_pos hp hz) hv))))

theorem Peak.orbit_center_equal (h : Peak p p z)
    (hl : ∀ r∈l, ¬2∣r ∧ r∣z) (hp : (∏ r∈l,r)^(k+1)<p) :
    Q p z^k<orbitCommon p z l^(k+1) := by
  have he := h.orbit_center_total hl (Nat.succ_pos k) hp
  rw [Nat.pow_succ (Q ..)] at he
  exact Nat.lt_of_mul_lt_mul_right he

end A211384Rounding
#print axioms A211384Rounding.orbit_center_union
#print axioms A211384Rounding.Peak.orbit_center_total
#print axioms A211384Rounding.Peak.orbit_center_equal
