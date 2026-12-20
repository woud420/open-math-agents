import A211384Track22CofaceMerge
import A211384Track22FiniteCofaceRaw
import A211384Track22FiniteJointLossLift

/-!
# A prefix lcm with a fixed denominator, in either order
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem face_merge_lcm (hu : 0<u) (hv : 0<v) :
    residual (Nat.lcm u v) c=Nat.lcm (residual u c) (residual v c) := by
  have hh := Nat.lcm_pos hu hv
  apply Nat.dvd_antisymm
  · apply (residual_spec hh).mpr
    exact Nat.lcm_dvd ((residual_spec hu).mp (Nat.dvd_lcm_left ..))
      ((residual_spec hv).mp (Nat.dvd_lcm_right ..))
  exact Nat.lcm_dvd (corner_restrict hu hh (Nat.dvd_lcm_left ..) (Nat.dvd_refl _))
    (corner_restrict hv hh (Nat.dvd_lcm_right ..) (Nat.dvd_refl _))

def faceUse (u c v : Nat) := residual u (residual c v)

theorem face_use_pos (hu : 0<u) : 0<faceUse u c v :=
  Nat.pos_of_dvd_of_pos (residual_dvd ..) hu

theorem face_use_mono (hu : 0<u) (hc : 0<c) (hd : x∣y) :
    faceUse u c x∣faceUse u c y :=
  corner_restrict hu hu (Nat.dvd_refl _)
    (corner_restrict hc hc (Nat.dvd_refl _) hd)

theorem face_use_merge (hu : 0<u) (hc : 0<c) (hx : 0<x) (hy : 0<y) :
    faceUse u c (Nat.lcm x y)∣Nat.lcm (faceUse u c x) (faceUse u c y) := by
  apply (Nat.factorization_le_iff_dvd (face_use_pos hu).ne'
    (Nat.lcm_pos (face_use_pos hu) (face_use_pos hu)).ne').mp
  intro t
  rw [Nat.factorization_lcm (face_use_pos hu).ne' (face_use_pos hu).ne',Finsupp.sup_apply]
  unfold faceUse
  have hj (v : Nat) := Nat.pos_of_dvd_of_pos (residual_dvd c v) hc
  simp only [joint_value_residual hu (hj _),joint_value_residual hc (Nat.lcm_pos hx hy),
    joint_value_residual hc hx,joint_value_residual hc hy,Nat.factorization_lcm hx.ne' hy.ne',
    Finsupp.sup_apply]
  omega

end A211384Rounding
#print axioms A211384Rounding.face_merge_lcm
#print axioms A211384Rounding.face_use_pos
#print axioms A211384Rounding.face_use_mono
#print axioms A211384Rounding.face_use_merge
