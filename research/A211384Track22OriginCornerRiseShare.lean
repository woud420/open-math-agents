import A211384Track22OriginCornerRiseCross
import A211384Track22OriginCornerCancel

/-!
# A smaller new numerator requires strictly more cancellation
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem rise_residual_lcm (hu : 0<u) :
    residual u v*v=Nat.lcm u v := by
  apply Nat.dvd_antisymm
  · exact corner_recover hu (Nat.dvd_lcm_right ..) (Nat.dvd_lcm_left ..)
  exact Nat.lcm_dvd ((residual_spec hu).mp (Nat.dvd_refl _)) (Nat.dvd_mul_left ..)

theorem rise_unit (hu : 0<u) (hd : u∣v) : residual u v=1 :=
  Nat.eq_one_of_dvd_one ((residual_spec hu).mpr (by rwa [Nat.one_mul]))

theorem rise_residual_strict (hu : 0<u) (hn : ¬u∣v) :
    1<residual u v := by
  have hh := Nat.pos_of_dvd_of_pos (residual_dvd u v) hu
  apply Nat.lt_of_not_ge
  intro hl
  apply hn
  have he : residual u v=1 := by omega
  have hd := (residual_spec (v:=v) hu).mp (Nat.dvd_refl _)
  rwa [he,Nat.one_mul] at hd

theorem rise_residual_total (hu : 0<u)
    (ha : x≤u)
    (hh : residual u v<residual x y) :
    Nat.gcd x y<Nat.gcd u v := by
  apply Nat.lt_of_not_ge
  intro hc
  have ht := Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right hh (Nat.gcd_pos_of_pos_left _ hu))
    (Nat.mul_le_mul_left _ hc)
  rw [residual_mul,residual_mul] at ht
  exact Nat.not_le_of_gt ht ha

end A211384Rounding
#print axioms A211384Rounding.rise_residual_lcm
#print axioms A211384Rounding.rise_unit
#print axioms A211384Rounding.rise_residual_strict
#print axioms A211384Rounding.rise_residual_total
