import A211384Track22OffsetLWideCube

/-!
# Eliminating thirty seven and forty three under the predecessor bounds
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}

theorem off_wide_medium (he : y^3≤b^10*z^2) (hf : z^7≤b^31*t^3) :
    y^2*z≤b^17*t := by
  apply (Nat.pow_le_pow_iff_left (by decide : 3≠0)).mp
  rw [Nat.mul_pow,←Nat.pow_mul,Nat.mul_pow (b^17),←Nat.pow_mul, Nat.mul_comm 2 3,
    Nat.pow_mul y]
  apply Nat.le_trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left he 2))
  rw [Nat.mul_pow,←Nat.pow_mul b,←Nat.pow_mul z,Nat.mul_assoc,←Nat.pow_add]
  apply Nat.le_trans (Nat.mul_le_mul_left _ hf)
  rw [←Nat.mul_assoc,←Nat.pow_add]

theorem off_wide_plan (hp : IsPrime p) (hl : 37≤p) (hh : p≤43) (hr : p%3=1) :
    NinePlan p 17 := by
  refine ⟨hp,by omega,by omega,hr,?_,?_,?_⟩
  · intro n x t b h hx ht hn hc hf hh' hg
    have hl' : OffFivePlan p 0 5 := ⟨.inr (.inl rfl),by rw [Nat.pow_zero];omega,
      by rw [Nat.pow_zero];omega,
      by intro;rw [Nat.pow_zero];omega,by omega⟩
    exact Nat.le_trans (h.off_five_square (by omega) hl' hx ht hn hc hf hh' hg)
      (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right
        (Nat.lt_of_lt_of_le (q_pos (by decide) (by omega)) hc) (by decide)))
  · intro n y z t b h hy hz _ ht hn hf hg hh' hi hu hj hk
    exact h.off_wide_short hl hh hy hz ht hn hf hg hh' hi hu hj hk
  intro n y z t b h hy hz hu ht hn hf hg hh' hi hj hk
  have hpt := Nat.mul_le_mul_right t hl
  exact off_wide_medium
    (h.off_wide_cube hl (by omega) hy hz hu (by omega) hf hg hh' hi)
    (h.off_wide_bound hl hh (by omega) ht hn hh' hi hj hk)

theorem fixed_step_37 (b c : Nat) : FixedStep 37 b c := by
  apply NinePlan.step (k:=17)
  apply off_wide_plan _ (by decide) (by decide) (by decide)
  refine ⟨by decide,?_⟩
  intro d hd
  have hl := Nat.le_of_dvd (by decide : 0<37) hd
  revert hd
  interval_cases d <;> decide

theorem fixed_step_43 (b c : Nat) : FixedStep 43 b c := by
  apply NinePlan.step (k:=17)
  apply off_wide_plan _ (by decide) (by decide) (by decide)
  refine ⟨by decide,?_⟩
  intro d hd
  have hl := Nat.le_of_dvd (by decide : 0<43) hd
  revert hd
  interval_cases d <;> decide

end A211384Rounding
#print axioms A211384Rounding.off_wide_medium
#print axioms A211384Rounding.off_wide_plan
#print axioms A211384Rounding.fixed_step_37
#print axioms A211384Rounding.fixed_step_43
