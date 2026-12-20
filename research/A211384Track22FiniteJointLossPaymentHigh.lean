import A211384Track22FiniteJointLossPrincipal

/-!
# The same prime survives every pair of deletions with the larger exponent
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem joint_paid_near {b : Nat} (hx : 0<x) (hc : 0<c)
    (ht : IsPrime t) (hw : 0<w)
    (hd : t^w∣residual x (b*jointPay z c)) :
    t^(4*jointExp t (jointHigh z)+w)∣residual x (b*c) := by
  have hh := Nat.pos_of_dvd_of_pos (residual_dvd x b) hx
  rw [residual_cancel hx] at hd ⊢
  exact joint_power_paid hh hc ht hd hw

theorem joint_paid_spot (hp : 0<p) (hq : 0<q) (hz : 0<z) (hr : r∈z.primeFactors)
    (hs : JointSpot p q z (jointPay z c) u v r) :
    JointSpot p q z c u v r := by
  have hh : jointAll p q z (jointPay z c) r∣jointAll p q z c r := by
    apply Finset.lcm_dvd
    intro s hs
    have hx := joint_cell_pos hp hq hr hs
    exact Nat.dvd_trans (corner_restrict hx hx (Nat.dvd_refl _) (Nat.dvd_mul_left ..))
      (joint_all_member hs)
  have hv := Nat.le_of_dvd (joint_all_pos hp hq hr) hh
  exact ⟨lt_of_lt_of_le hs.1 (Nat.pow_le_pow_left hv _),
    lt_of_lt_of_le hs.2.1 hv,joint_all_span hp hq hr,joint_all_loss hp hq hz hr⟩

theorem joint_paid_marked (hp : 0<p) (hq : 0<q)
    (hi : CornerIndex z i) (hj : CornerIndex z j)
    (hc : 0<c) (ht : IsPrime t) (hw : 0<w)
    (hh : JointMarked p q z (jointPay z c) u v (t^w) i j) :
    JointMarked p q z c u v (t^(4*jointExp t (jointHigh z)+w)) i j := by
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
  have hd : c∣jointPay z c := Nat.dvd_mul_left ..
  exact ⟨joint_paid_spot hp hq hz hr' h₁,joint_paid_spot hq hp hz hs' h₂,
    lt_of_lt_of_le h₃ (Nat.pow_le_pow_left (Nat.le_of_dvd hy
      (corner_restrict hx hx (Nat.dvd_refl _) hd)) _),joint_power_paid hx hc ht h₄ hw,
    joint_paid_near hu hc ht hw h₅,joint_paid_near hv hc ht hw h₆⟩

end A211384Rounding
#print axioms A211384Rounding.joint_paid_near
#print axioms A211384Rounding.joint_paid_spot
#print axioms A211384Rounding.joint_paid_marked
