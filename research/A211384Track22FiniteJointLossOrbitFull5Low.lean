import A211384Track22FiniteJointLossOrbitFullDirect

/-!
# The least prime five and third prime below seventeen
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem Prior.joint_full_five_low (h : Prior n) (o : JointFull z 5 r s t u v w) (hn : z≤n)
    (hm : a z=modulus z) (ha : a (2*z)=modulus (2*z)) (hi : s<17) :
    a (2*z)^2≤a (z-1)^7 := by
  have h₁ := o.hr
  have h₂ := o.hs
  have h₃ := o.ht
  have h₄ := o.hu
  have h₅ := o.hv
  have h₆ := o.hw
  obtain ⟨hr,hs,ht,hu,hv,hw,hl,_,_,hk⟩ := o.five
  have hs' := joint_orbit_primes (joint_orbit_factor o.fs).prime (by omega)
  have h₇ : 5*s≤3*v := by
    by_cases hh : 13≤s
    · have := hl hh
      omega
    omega
  have h₈ : 5*r≤2*w := by
    by_cases hh : 11≤r
    · by_cases hh' : w<31
      · have := hk hh hh'
        omega
      omega
    omega
  obtain ⟨x,hx,hd⟩ := o.decomp
  have hv' := o.cost hx hd hm ha
  let y := (r*(s*(t*(u*(v*(w*x))))))
  have hy : 0<y := by unfold y;repeat' first | apply Nat.mul_pos | omega
  have he : z=5*y := hd
  have dr : r∣y := ⟨(s*(t*(u*(v*(w*x))))),by unfold y;ac_rfl⟩
  have er : y/r=(s*(t*(u*(v*(w*x))))) := by
    change (r*(s*(t*(u*(v*(w*x))))))/r=_
    rw [show (r*(s*(t*(u*(v*(w*x))))))=r*(s*(t*(u*(v*(w*x))))) by ac_rfl, Nat.mul_div_cancel_left _ (by omega)]
  have ds : s∣y := ⟨(r*(t*(u*(v*(w*x))))),by unfold y;ac_rfl⟩
  have es : y/s=(r*(t*(u*(v*(w*x))))) := by
    change (r*(s*(t*(u*(v*(w*x))))))/s=_
    rw [show (r*(s*(t*(u*(v*(w*x))))))=s*(r*(t*(u*(v*(w*x))))) by ac_rfl, Nat.mul_div_cancel_left _ (by omega)]
  have dt : t∣y := ⟨(r*(s*(u*(v*(w*x))))),by unfold y;ac_rfl⟩
  have et : y/t=(r*(s*(u*(v*(w*x))))) := by
    change (r*(s*(t*(u*(v*(w*x))))))/t=_
    rw [show (r*(s*(t*(u*(v*(w*x))))))=t*(r*(s*(u*(v*(w*x))))) by ac_rfl, Nat.mul_div_cancel_left _ (by omega)]
  have du : u∣y := ⟨(r*(s*(t*(v*(w*x))))),by unfold y;ac_rfl⟩
  have eu : y/u=(r*(s*(t*(v*(w*x))))) := by
    change (r*(s*(t*(u*(v*(w*x))))))/u=_
    rw [show (r*(s*(t*(u*(v*(w*x))))))=u*(r*(s*(t*(v*(w*x))))) by ac_rfl, Nat.mul_div_cancel_left _ (by omega)]
  have dv : v∣y := ⟨(r*(s*(t*(u*(w*x))))),by unfold y;ac_rfl⟩
  have ev : y/v=(r*(s*(t*(u*(w*x))))) := by
    change (r*(s*(t*(u*(v*(w*x))))))/v=_
    rw [show (r*(s*(t*(u*(v*(w*x))))))=v*(r*(s*(t*(u*(w*x))))) by ac_rfl, Nat.mul_div_cancel_left _ (by omega)]
  have dw : w∣y := ⟨(r*(s*(t*(u*(v*x))))),by unfold y;ac_rfl⟩
  have ew : y/w=(r*(s*(t*(u*(v*x))))) := by
    change (r*(s*(t*(u*(v*(w*x))))))/w=_
    rw [show (r*(s*(t*(u*(v*(w*x))))))=w*(r*(s*(t*(u*(v*x))))) by ac_rfl, Nat.mul_div_cancel_left _ (by omega)]
  have h₉ := h.joint_full_direct_five hy (by omega) dr ds dt du dv dw (by omega)
    (by omega) (by omega) (by omega) (odd_prime_not_even (joint_orbit_factor o.fr).prime
      (by omega)) (odd_prime_not_even (joint_orbit_factor o.fu).prime (by omega)) h₈ h₇
  unfold jointFiveQ jointFiveAt at h₉
  rw [er,es,et,eu,ev,ew,←he] at h₉
  unfold SpanDoubleCost at hv'
  apply le_trans (Nat.pow_le_pow_left hv' 2)
  exact le_trans (le_of_eq (by unfold y;ac_rfl)) h₉

end A211384Rounding
#print axioms A211384Rounding.Prior.joint_full_five_low
