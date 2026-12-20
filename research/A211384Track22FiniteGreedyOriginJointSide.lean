import A211384Track22FiniteGreedyOriginJointBook

/-!
# A surviving joint charge divides each surviving one-sided charge
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem origin_joint_side (hp : 1<p) (hq : 0<q) (hz : 0<z)
    (hi : CornerIndex z i) (hj : CornerIndex z j) (hd : c∣d) :
    originJoint p q z d i j∣originLevelCost p z (originCancel p q z c) i := by
  have h₀ := positive (Nat.mul_pos (by omega : 0<p) hi.1)
  have h₁ := positive (Nat.mul_pos hq hj.1)
  have h₂ := Nat.mul_pos hq hz
  apply Nat.dvd_gcd
  · apply Nat.dvd_trans (Nat.gcd_dvd_left ..)
    rw [cornerRaw,←residual_cancel (Nat.mul_pos h₀ h₁),
      ←residual_scale h₀ (positive h₂)]
    apply corner_restrict (Nat.mul_pos h₀ h₁) (Nat.mul_pos h₀ (positive h₂))
      (Nat.mul_dvd_mul_left _ (divides (Nat.mul_dvd_mul_left _ hj.2.2)))
    rw [originCancel,Nat.mul_assoc (a z),Nat.mul_right_comm (K ..),pitch hp h₂,
      ←Nat.mul_assoc p q,←Nat.mul_assoc (a z)]
    exact Nat.mul_dvd_mul_left _ hd
  exact Nat.dvd_trans (Nat.gcd_dvd_right ..) (Nat.dvd_trans
    (corner_charge (by omega) hq hi.1 hj.1) (Nat.gcd_dvd_left ..))

theorem origin_joint_cleared (hp : 1<p) (hq : 0<q) (hz : 0<z)
    (hi : CornerIndex z i) (hj : CornerIndex z j) (hd : c∣d)
    (hh : originDeepCost p z (originCancel p q z c) b k*c∣d)
    (he : i∉originClose p z (originCancel p q z c) b k) :
    originJoint p q z d i j∣b := by
  by_cases ha : i∈originActive p z (originCancel p q z c) b
  · have hv : i∈originDeep p z (originCancel p q z c) b k :=
      Finset.mem_filter.mpr ⟨ha,Nat.le_of_not_lt (fun h=>he
        (Finset.mem_filter.mpr ⟨(corner_row_iff hz).mpr hi,ha,h⟩))⟩
    have hu := origin_pool_covers (by omega : 0<p)
      (fun _ hh=>origin_deep_row hz hh) hv (originCancel p q z c)
    apply Nat.dvd_trans (origin_joint_side hp hq hz hi hj (Nat.dvd_refl d))
    apply origin_piece_zero (by omega) hi.1
    apply Nat.dvd_trans hu
    change originDeepCost _ _ _ _ _*(a z*(K p (q*z)*c))∣a z*(K p (q*z)*d)
    rw [Nat.mul_left_comm (originDeepCost ..),Nat.mul_left_comm (originDeepCost ..)]
    exact Nat.mul_dvd_mul_left _ (Nat.mul_dvd_mul_left _ hh)
  exact Nat.dvd_trans (origin_joint_side hp hq hz hi hj hd) (of_not_not
    (fun h=>ha (Finset.mem_filter.mpr ⟨(corner_row_iff hz).mpr hi,h⟩)))

end A211384Rounding
#print axioms A211384Rounding.origin_joint_side
#print axioms A211384Rounding.origin_joint_cleared
