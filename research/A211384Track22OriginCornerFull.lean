import A211384Track22OriginCornerPath

/-!
# Nondivisibility at every earlier quotient above the source
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem SideSource.corner_route_full (h : SideSource p z t x u) (hp : 0<p)
    (hd : t^k∣lossDiv p q z)
    (hx : x∣w) (hw : w∣z) (hz : 0<z) :
    t^k∣lossDiv p (q*(z/w)) w := by
  have hw' := Nat.pos_of_dvd_of_pos hw hz
  have he : z=z/w*w := (Nat.div_mul_cancel hw).symm
  have hu : z/w∣u := by
    apply Nat.dvd_of_mul_dvd_mul_right h.positive
    rw [←h.base]
    exact Nat.dvd_trans (Nat.mul_dvd_mul_left _ hx) (by rw [←he];exact Nat.dvd_refl _)
  have hr := Nat.pos_of_mul_pos_right (by omega : 0<z/w*w)
  have hc := h.clean_prime hp hu hr he
  have hi : Q p z∣Q (z/w) (p*w)*Q p w := by
    rw [←ratio_swap hw',←he]
    exact Nat.dvd_mul_right ..
  apply (hc.pow_left k).dvd_of_dvd_mul_left
  rw [lossDiv,Nat.mul_assoc q,←he]
  exact Nat.dvd_trans hd (residual_step (q_pos hp hz) (q_pos hp hw') hi)

theorem SideSource.corner_separation (h : SideSource p z t x u) (hp : 0<p)
    (hd : t^k∣lossDiv p q z) (ht : 1<t^k)
    (hx : x∣w) (hw : w∣z) (hz : 0<z) :
    ¬Q p w∣Q p (q*z) := by
  intro ha
  have hv := h.corner_route_full hp hd hx hw hz
  rw [lossDiv,Nat.mul_assoc q,Nat.div_mul_cancel hw] at hv
  have hh : residual (Q p w) (Q p (q*z)) ∣ 1 :=
    (residual_spec (q_pos hp (Nat.pos_of_dvd_of_pos hw hz))).mpr
    (by rw [Nat.one_mul];exact ha)
  exact Nat.ne_of_gt ht (Nat.eq_one_of_dvd_one (Nat.dvd_trans hv hh))

end A211384Rounding
#print axioms A211384Rounding.SideSource.corner_route_full
#print axioms A211384Rounding.SideSource.corner_separation
