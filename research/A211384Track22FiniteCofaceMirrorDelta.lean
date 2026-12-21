import A211384Track22FiniteCofaceMirrorExchange

/-!
# Only the increase in the common quotient factor needs to be charged
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem mirror_min_delta (hx : 0<x) (hy : 0<y) (hu : 0<u) (hv : 0<v) :
    Nat.gcd (residual x u) (residual y v)∣
      residual (Nat.gcd x y) (Nat.gcd u v) := by
  have ha := Nat.pos_of_dvd_of_pos (residual_dvd x u) hx
  have hb := Nat.pos_of_dvd_of_pos (residual_dvd y v) hy
  have hc := Nat.gcd_pos_of_pos_left y hx
  have hd := Nat.gcd_pos_of_pos_left v hu
  apply (Nat.factorization_le_iff_dvd (Nat.gcd_pos_of_pos_left _ ha).ne'
    (Nat.pos_of_dvd_of_pos (residual_dvd _ (Nat.gcd u v)) hc).ne').mp
  intro t
  rw [joint_value_residual hc hd,Nat.factorization_gcd ha.ne' hb.ne',
    Nat.factorization_gcd hx.ne' hy.ne',Nat.factorization_gcd hu.ne' hv.ne',
    Finsupp.inf_apply,Finsupp.inf_apply,Finsupp.inf_apply,
    joint_value_residual hx hu,joint_value_residual hy hv]
  omega

theorem mirror_rise_normal (hp : 0<p) (hr : 0<r) (hx : 0<x) :
    riseNum p r x=residual (Q r (p*x)) (Q r x) := by
  rw [rise_num_terms hp hr hx,Nat.mul_comm p r,Nat.mul_comm (a (p*x))]
  exact (rise_num_terms hr hp hx).symm

theorem mirror_exchange_bound (hp : 0<p) (hr : 0<r) (hs : 0<s) (hx : 0<x) :
    Nat.gcd (mirrorExchange p r x) (mirrorExchange p s x)∣
      residual (G r s (p*(p*x))) (G r s (p*x))*Nat.lcm (lossDiv p r x) (lossDiv p s x) := by
  have he := Nat.mul_pos hp hx
  have hv := Nat.mul_pos hp he
  have ha := mirror_min_delta (q_pos hr hv) (q_pos hs hv) (q_pos hr he) (q_pos hs he)
  unfold mirrorExchange
  rw [mirror_rise_normal hp hr he,mirror_rise_normal hp hs he]
  refine Nat.dvd_trans ?_ (Nat.mul_dvd_mul_right ha _)
  rw [←Nat.gcd_mul_right]
  exact Nat.dvd_gcd (Nat.dvd_trans (Nat.gcd_dvd_left ..)
    (Nat.mul_dvd_mul_left _ (Nat.dvd_lcm_left ..))) (Nat.dvd_trans (Nat.gcd_dvd_right ..)
    (Nat.mul_dvd_mul_left _ (Nat.dvd_lcm_right ..)))

end A211384Rounding
#print axioms A211384Rounding.mirror_min_delta
#print axioms A211384Rounding.mirror_rise_normal
#print axioms A211384Rounding.mirror_exchange_bound
