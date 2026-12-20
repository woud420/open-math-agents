import A211384Track22OriginCornerOrderPeak

/-!
# The whole power persists at every point above its source
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem SideSource.corner_path (h : SideSource p z t x u) (hp : 0<p)
    (hd : t^k∣lossDiv p q z)
    (hx : x∣w) (hw : w∣z) (hz : 0<z) :
    t^k∣Q p w := by
  have hw' := Nat.pos_of_dvd_of_pos hw hz
  have he : z=z/w*w := (Nat.div_mul_cancel hw).symm
  have hu : z/w∣u := by
    apply Nat.dvd_of_mul_dvd_mul_right h.positive
    rw [←h.base]
    exact Nat.dvd_trans (Nat.mul_dvd_mul_left _ hx) (by rw [←he];exact Nat.dvd_refl _)
  have hr := Nat.pos_of_mul_pos_right (by omega : 0<z/w*w)
  have hc := h.clean_prime hp hu hr he
  have hv := Nat.dvd_trans hd (show lossDiv p q z∣Q p z from residual_dvd ..)
  have hg := ratio_swap (p:=p) (r:=z/w) hw'
  rw [←he] at hg
  exact (hc.pow_left k).dvd_of_dvd_mul_left
    (by rw [←hg];exact Nat.dvd_mul_right_of_dvd hv _)

end A211384Rounding
#print axioms A211384Rounding.SideSource.corner_path
