import A211384Track22OriginCorner

/-!
# Dividing a denominator by an inherited factor
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem corner_cancel (hu : 0<u) (hh : x∣residual u v)
    (he : x*v=y) :
    residual u y*x=residual u v := by
  apply Nat.dvd_antisymm
  · obtain ⟨b,hb⟩ := hh
    rw [hb,Nat.mul_comm x b]
    apply Nat.mul_dvd_mul_right
    rw [residual_spec hu,←he,←Nat.mul_assoc,Nat.mul_comm b x,←hb]
    exact (residual_spec hu).mp (Nat.dvd_refl _)
  rw [residual_spec hu,Nat.mul_assoc,he]
  exact (residual_spec hu).mp (Nat.dvd_refl _)

theorem corner_recover (hu : 0<u)
    (hl : v∣b) (hd : u∣b) : residual u v*v∣b := by
  obtain ⟨c,rfl⟩ := hl
  rw [Nat.mul_comm v c] at hd ⊢
  exact Nat.mul_dvd_mul_right ((residual_spec hu).mpr hd) _

end A211384Rounding
#print axioms A211384Rounding.corner_cancel
#print axioms A211384Rounding.corner_recover
