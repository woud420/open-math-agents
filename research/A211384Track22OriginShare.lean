import A211384Track22OriginTriple

/-!
# Transferring a reduced side factor to an earlier quotient
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem share_cancel (hu : 0<u) (hv : 0<v) (h : residual u x∣residual v y) :
    residual (residual u x) b∣residual (residual v y) b := by
  apply (residual_spec (Nat.pos_of_dvd_of_pos (residual_dvd ..) hu)).mpr
  exact Nat.dvd_trans h ((residual_spec (Nat.pos_of_dvd_of_pos (residual_dvd ..) hv)).mp
    (Nat.dvd_refl _))

end A211384Rounding
#print axioms A211384Rounding.share_cancel
