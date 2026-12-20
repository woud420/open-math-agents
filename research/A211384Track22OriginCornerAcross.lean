import A211384Track22OriginCornerFull

/-!
# Transfer a power across earlier updated quotients without an exponent bound at the top
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem SideSource.corner_delay (h : SideSource q z t y v)
    (hq : 0<q) (hy : y∣w) (hw : w∣z) (hz : 0<z)
    (hi : 0< i) (hd : t^k∣residual i (Q p (q*z))) :
    t^k∣residual i (Q p (q*w)) := by
  have hw' := Nat.pos_of_dvd_of_pos hw hz
  have he : z=z/w*w := (Nat.div_mul_cancel hw).symm
  have hu : z/w∣v := by
    apply Nat.dvd_of_mul_dvd_mul_right h.positive
    rw [←h.base]
    exact Nat.dvd_trans (Nat.mul_dvd_mul_left _ hy) (by rw [←he];exact Nat.dvd_refl _)
  have hr := Nat.pos_of_mul_pos_right (by omega : 0<z/w*w)
  have hc := h.clean_prime hq hu hr he
  apply (hc.pow_left _).dvd_of_dvd_mul_right
  apply Nat.dvd_trans hd
  apply (residual_spec hi).mpr
  rw [Nat.mul_assoc,Nat.mul_comm (Q (z/w) (q*w))]
  have ha := ratio_swap (p:=p) (r:=z/w) (Nat.mul_pos hq hw')
  rw [Nat.mul_left_comm (z/w) q w,←he] at ha
  rw [ha]
  apply Nat.dvd_trans ((residual_spec hi (v:=Q p (q*w))).mp (Nat.dvd_refl _))
  exact Nat.mul_dvd_mul_left _ (Nat.dvd_mul_left ..)

theorem SideSource.corner_route_late (h : SideSource p z t x u)
    (hp : 0<p) (hq : 0<q) (hx : x∣w) (hw : w∣z) (hz : 0<z) (ht : IsPrime t)
    (hd : t^(b+k)∣lossDiv p q z) (hb : ¬t^(b+1)∣lossDiv p q w) :
    t^k∣residual (Q p (q*w)) (Q p (q*z)) := by
  have hv := h.corner_route_full hp hd hx hw hz
  rw [lossDiv,Nat.mul_assoc q,Nat.div_mul_cancel hw] at hv
  have hw' := Nat.pos_of_dvd_of_pos hw hz
  exact corner_split_power ht (Nat.dvd_trans hv
    (residual_route (q_pos hp hw') (q_pos hp (Nat.mul_pos hq hw')))) hb

theorem corner_across (hp : 0<p) (hq : 0<q) (hz : 0<z)
    (h : SideSource p z t x u) (h' : SideSource q z t y v)
    (hx : x∣i) (hi : i∣z) (hy : y∣j) (hj : j∣z) (ht : IsPrime t)
    (hd : t^(b+k)∣lossDiv p q z) (hb : ¬t^(b+1)∣lossDiv p q i) :
    t^k∣residual (Q p (q*i)) (Q p (q*j)) :=
  h'.corner_delay hq hy hj hz (q_pos hp (Nat.mul_pos hq (Nat.pos_of_dvd_of_pos hi hz)))
    (h.corner_route_late hp hq hx hi hz ht hd hb)

end A211384Rounding
#print axioms A211384Rounding.SideSource.corner_delay
#print axioms A211384Rounding.SideSource.corner_route_late
#print axioms A211384Rounding.corner_across
