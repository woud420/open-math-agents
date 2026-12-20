import A211384Track22FiniteTieFree

/-!
# The first unpaid factor survives both the other deletions and the shared allowance
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

variable {l : List Nat}

def tieFreeEntry (p x b c : Nat) (l : List Nat) (d i : Nat) :=
  residual (tieAt p x i) (b^i.log2*Nat.lcm c (tieExcept (tieLayer p x b) l d))

theorem tie_free_unpaid (hp : 0<p) (hi : 0< i) :
    residual (tieFreeEntry p x b c l d i) b=
      residual (tieDiscount p x b i) (Nat.lcm c (tieExcept (tieLayer p x b) l d)) := by
  rw [tieFreeEntry,←residual_cancel (tie_at_pos hp hi),
    show b^i.log2*Nat.lcm c (tieExcept (tieLayer p x b) l d)*b=
      b^(i.log2+1)*Nat.lcm c (tieExcept (tieLayer p x b) l d) by rw [Nat.pow_succ];ac_rfl,
    residual_cancel (tie_at_pos hp hi)]
  rfl

theorem tie_free_own (hp : 0<p) (hd : 0<d) (hi : 0< i) (he : i∣d) :
    residual (tieFreeEntry p x b c l d i) b∣tieMargin (tieLayer p x b) l d := by
  rw [tie_free_unpaid hp hi]
  apply (residual_spec (Nat.pos_of_dvd_of_pos (residual_dvd ..) (tie_at_pos hp hi))).mpr
  exact Nat.dvd_trans (tie_layer_term hd hi he)
    (Nat.dvd_trans ((residual_spec (tie_layer_pos hp hd)).mp (Nat.dvd_refl _))
      (Nat.mul_dvd_mul_left _ (Nat.dvd_lcm_right ..)))

theorem tie_free_fresh (hp : 0<p) (hi : 0< i) :
    residual (tieFreeEntry p x b c l d i) b∣residual (tieDiscount p x b i) c := by
  rw [tie_free_unpaid hp hi]
  have ht : 0<tieDiscount p x b i := Nat.pos_of_dvd_of_pos (residual_dvd ..) (tie_at_pos hp hi)
  apply (residual_spec ht).mpr
  exact Nat.dvd_trans ((residual_spec ht).mp (Nat.dvd_refl _))
    (Nat.mul_dvd_mul_left _ (Nat.dvd_lcm_left ..))

end A211384Rounding
#print axioms A211384Rounding.tie_free_unpaid
#print axioms A211384Rounding.tie_free_own
#print axioms A211384Rounding.tie_free_fresh
