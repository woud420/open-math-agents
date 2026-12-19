import A211384Track22OffsetLSevenShort

/-!
# Eliminating sixty one and sixty seven under the predecessor bounds
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}

theorem off_seven_medium (he : y^4≤b^15*z^3) (hf : z^5≤b^26*t^2) :
    y^2*z≤b^21*t := by
  apply (Nat.pow_le_pow_iff_left (by decide : 2≠0)).mp
  rw [Nat.mul_pow,←Nat.pow_mul,Nat.mul_pow (b^21),←Nat.pow_mul]
  apply Nat.le_trans (Nat.mul_le_mul_right _ he)
  rw [Nat.mul_assoc,←Nat.pow_add]
  apply Nat.le_trans (Nat.mul_le_mul_left _ hf)
  rw [←Nat.mul_assoc,←Nat.pow_add]
  exact Nat.mul_le_mul_right _ (by
    by_cases hb : b=0
    · rw [hb]
    exact Nat.pow_le_pow_right (by omega) (by decide))

theorem off_seven_upgrade (hb : 0<b) (hz : 0<z) (he : y^3≤b^10*z^2) :
    y^4≤b^15*z^3 := by
  apply (Nat.pow_le_pow_iff_left (by decide : 3≠0)).mp
  rw [←Nat.pow_mul,Nat.mul_comm 4 3,Nat.pow_mul y,Nat.mul_pow,←Nat.pow_mul b,←Nat.pow_mul z]
  apply Nat.le_trans (Nat.pow_le_pow_left he 4)
  rw [Nat.mul_pow,←Nat.pow_mul b,←Nat.pow_mul z]
  exact Nat.mul_le_mul (Nat.pow_le_pow_right hb (by decide)) (Nat.pow_le_pow_right hz (by decide))

theorem off_seven_plan (hp : IsPrime p) (hl : 61≤p) (hh : p≤67) (hr : p%3=1) :
    NinePlan p 21 := by
  refine ⟨hp,by omega,by omega,hr,?_,?_,?_⟩
  · intro n x t b h hx ht hn hc hf hh' hg
    have hl' : OffFivePlan p 0 7 := ⟨.inr (.inr rfl),by rw [Nat.pow_zero];omega,
      by rw [Nat.pow_zero];omega,by omega,by intro;rw [Nat.pow_zero];omega⟩
    exact Nat.le_trans (h.off_five_square (by omega) hl' hx ht hn hc hf hh' hg)
      (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right
        (Nat.lt_of_lt_of_le (q_pos (by decide) (by omega)) hc) (by decide)))
  · intro n y z t b h hy hz _ ht hn hf hg hh' hi hu hj hk
    exact Nat.le_trans (h.off_seven_short hl hh hy hz ht hn hf hg hh' hi hu hj hk)
      (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right
        (Nat.lt_of_lt_of_le (q_pos (by decide) (by omega)) hf) (by decide)))
  intro n y z t b h hy hz hu ht hn hf hg hh' hi hj hk
  have hpt := Nat.mul_le_mul_right t hl
  apply off_seven_medium _ (h.off_six_bound (by omega) hh (by omega) ht hn hh' hi hj hk)
  by_cases h' : z≤10*y
  · exact off_seven_upgrade (Nat.lt_of_lt_of_le (q_pos (by decide) (by omega)) hf)
      (q_pos (by omega) (by omega)) (h.off_seven_cube hl hh hy hz hu h' (by omega) hf hg hh' hi)
  exact h.off_seven_cube_upper hl hh hy hu (by omega) (by omega) hf hg hh' hi

theorem fixed_step_61 (b c : Nat) : FixedStep 61 b c := by
  apply NinePlan.step (k:=21)
  apply off_seven_plan _ (by decide) (by decide) (by decide)
  refine ⟨by decide,?_⟩
  intro d hd
  have hl := Nat.le_of_dvd (by decide : 0<61) hd
  revert hd
  interval_cases d <;> decide

theorem fixed_step_67 (b c : Nat) : FixedStep 67 b c := by
  apply NinePlan.step (k:=21)
  apply off_seven_plan _ (by decide) (by decide) (by decide)
  refine ⟨by decide,?_⟩
  intro d hd
  have hl := Nat.le_of_dvd (by decide : 0<67) hd
  revert hd
  interval_cases d <;> decide

end A211384Rounding
#print axioms A211384Rounding.off_seven_medium
#print axioms A211384Rounding.off_seven_upgrade
#print axioms A211384Rounding.off_seven_plan
#print axioms A211384Rounding.fixed_step_61
#print axioms A211384Rounding.fixed_step_67
