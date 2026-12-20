import A211384Track22OriginCornerCancel
import A211384Track22FiniteCornerOld

/-!
# Exact multiplicative separation of the new and inherited charges
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem corner_before_old (hp : 0<p) (hq : 0<q) (hz : 0<z)
    (hi : CornerIndex z i) (hj : CornerIndex z j) :
    cornerBefore p q z i j*cornerBase p q z∣cornerOld p q z i j := by
  obtain ⟨c,hc⟩ := (show cornerBase p q z∣cornerOld p q z i j from Nat.dvd_lcm_left ..)
  rw [Nat.mul_comm] at hc
  rw [hc]
  apply Nat.mul_dvd_mul_right
  apply (corner_before_spec hz).mpr
  rintro u v ⟨hu,hv,hd,he,hl⟩
  rw [corner_raw_spec hp hq hu hv,CornerCovered,←hc]
  have h₁ := Nat.le_of_dvd hi.1 hd
  have h₂ := Nat.le_of_dvd hj.1 he
  apply Nat.dvd_trans _ (Nat.dvd_lcm_right ..)
  by_cases h : u< i
  · apply Nat.dvd_trans _ (Nat.dvd_lcm_left ..)
    exact Nat.mul_dvd_mul ((part_spec _ _ _).mp (Nat.dvd_refl _) _
      (Nat.mul_pos hp hu.1) (Nat.mul_lt_mul_of_pos_left h hp) (Nat.mul_dvd_mul_left _ hd))
      (divides (Nat.mul_dvd_mul_left _ he))
  apply Nat.dvd_trans _ (Nat.dvd_lcm_right ..)
  exact Nat.mul_dvd_mul (divides (Nat.mul_dvd_mul_left _ hd))
    ((part_spec _ _ _).mp (Nat.dvd_refl _) _ (Nat.mul_pos hq hv.1)
      (Nat.mul_lt_mul_of_pos_left (by omega : v<j) hq) (Nat.mul_dvd_mul_left _ he))

theorem corner_identity (hp : IsPrime p) (hq : IsPrime q) (hz : 0<z)
    (hi : CornerIndex z i) (hj : CornerIndex z j) :
    cornerRaw p q z i j=cornerNew p q z i j*cornerBefore p q z i j := by
  have hp' := Nat.zero_lt_of_lt hp.large
  have hq' := Nat.zero_lt_of_lt hq.large
  symm
  exact corner_cancel (Nat.mul_pos (positive (Nat.mul_pos hp' hi.1))
    (positive (Nat.mul_pos hq' hj.1))) (corner_before_raw hp' hq' hz hi hj)
    (Nat.dvd_antisymm (corner_before_old hp' hq' hz hi hj) (corner_old_before hp hq hz hi hj))

end A211384Rounding
#print axioms A211384Rounding.corner_before_old
#print axioms A211384Rounding.corner_identity
