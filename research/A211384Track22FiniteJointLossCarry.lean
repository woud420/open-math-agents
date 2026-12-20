import A211384Track22FiniteJointLossUnlimited

/-!
# Restoring all powers of a charged prime in every complementary residual
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem joint_carry (hx : 0<x) (hc : 0<c) (hb : 0<b)
    (ht : IsPrime t) (hm : 0<m) (hd : t^m∣residual x (c*b)) :
    t^(b.factorization t+m)∣residual x c := by
  have hh := (prime_iff.mp ht).pow_dvd_iff_le_factorization
    (Nat.pos_of_dvd_of_pos (residual_dvd _ _) hx).ne' |>.mp hd
  rw [joint_value_residual hx (Nat.mul_pos hc hb),joint_value_mul hc hb] at hh
  rw [(prime_iff.mp ht).pow_dvd_iff_le_factorization
    (Nat.pos_of_dvd_of_pos (residual_dvd _ _) hx).ne',joint_value_residual hx hc]
  omega

theorem joint_spot_reduce (hp : 0<p) (hq : 0<q) (hz : 0<z) (hr : r∈z.primeFactors)
    (hd : c∣b) (hs : JointSpot p q z b u v r) :
    JointSpot p q z c u v r := by
  have hh : jointAll p q z b r∣jointAll p q z c r := by
    apply Finset.lcm_dvd
    intro s hs
    have hx := joint_cell_pos hp hq hr hs
    exact Nat.dvd_trans (corner_restrict hx hx (Nat.dvd_refl _) hd) (joint_all_member hs)
  have hv := Nat.le_of_dvd (joint_all_pos hp hq hr) hh
  exact ⟨lt_of_lt_of_le hs.1 (Nat.pow_le_pow_left hv _),
    lt_of_lt_of_le hs.2.1 hv,joint_all_span hp hq hr,joint_all_loss hp hq hz hr⟩

theorem joint_carry_marked (hp : 0<p) (hq : 0<q)
    (hi : CornerIndex z i) (hj : CornerIndex z j)
    (hc : 0<c) (hb : 0<b) (ht : IsPrime t) (hw : 0<w)
    (hh : JointMarked p q z (c*b) u v (t^w) i j) :
    JointMarked p q z c u v (t^(b.factorization t+w)) i j := by
  intro r hr s hs
  have hr' := (joint_cover hi hr).1
  have hs' := (joint_cover hj hs).1
  have hz := Nat.zero_lt_of_lt hi.2.1
  have hx := joint_cell_pos hp hq hr' hs'
  have hy := Nat.pos_of_dvd_of_pos (residual_dvd (jointCell p q z r s) c) hx
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆⟩ := hh r hr s hs
  have hu : 0<spanRisePart p z r := Nat.pos_of_dvd_of_pos (residual_dvd ..)
    (positive (Nat.mul_pos hp (tie_mass_div hr').1))
  have hv : 0<spanRisePart q z s := Nat.pos_of_dvd_of_pos (residual_dvd ..)
    (positive (Nat.mul_pos hq (tie_mass_div hs').1))
  have hd : c∣c*b := Nat.dvd_mul_right ..
  rw [←Nat.mul_assoc] at h₅ h₆
  have h₇ := Nat.mul_pos (q_pos hp (Nat.mul_pos hq (tie_mass_div hs').1)) hc
  have h₈ := Nat.mul_pos (q_pos hq (Nat.mul_pos hp (tie_mass_div hr').1)) hc
  exact ⟨joint_spot_reduce hp hq hz hr' hd h₁,joint_spot_reduce hq hp hz hs' hd h₂,
    lt_of_lt_of_le h₃ (Nat.pow_le_pow_left (Nat.le_of_dvd hy
      (corner_restrict hx hx (Nat.dvd_refl _) hd)) _),joint_carry hx hc hb ht hw h₄,
    joint_carry hu h₇ hb ht hw h₅,joint_carry hv h₈ hb ht hw h₆⟩

end A211384Rounding
#print axioms A211384Rounding.joint_carry
#print axioms A211384Rounding.joint_spot_reduce
#print axioms A211384Rounding.joint_carry_marked
