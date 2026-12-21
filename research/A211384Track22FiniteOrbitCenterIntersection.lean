import A211384Track22FiniteOrbitCenterSmall

/-!
# Charging every deletion to one common term or two incomparable multipliers
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

variable {l : Finset Nat}

theorem Peak.orbit_center_intersection (h : Peak p q z)
    (hl : l.Nonempty) (hd : ∀ r∈l, ¬2∣r ∧ r∣z) (hm : m=l.lcm id)
    (hk : 0<k) (hq : (∏ r∈l,r)^k<q)
    (ht : ∀ t, IsPrime t → ¬OrbitMeeting l (fun r=>p*(z/r)) b t) :
    Q p z^k<(cofaceFree p z (z/m)*mirrorAllowance b (p*z))^k*Q q z := by
  have hp := Nat.zero_lt_of_lt h.pair.left.large
  have hz := Nat.zero_lt_of_lt h.base
  have hv : m∣z := by rw [hm];exact Finset.lcm_dvd fun i hi=>(hd i hi).2
  have hx := Nat.div_pos (Nat.le_of_dvd hz hv) (Nat.pos_of_dvd_of_pos hv hz)
  exact lt_of_lt_of_le (h.orbit_center_total hd hk hq)
    (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (Nat.le_of_dvd
      (Nat.mul_pos (coface_free_pos hp hx) (origin_quad_positive b (p*z)))
      (orbit_center_small hl hp hz (fun r hr=>(hd r hr).2) hm ht)) _))

theorem Peak.orbit_center_meeting (h : Peak p p z)
    (hl : l.Nonempty) (hd : ∀ r∈l, ¬2∣r ∧ r∣z) (hm : m=l.lcm id)
    (hp : (∏ r∈l,r)^(k+1)<p)
    (hu : (cofaceFree p z (z/m)*mirrorAllowance b (p*z))^(k+1)≤Q p z^k) :
    ∃ t, IsPrime t ∧ OrbitMeeting l (fun r=>p*(z/r)) b t := by
  by_contra! ht
  have he := h.orbit_center_intersection hl hd hm (Nat.succ_pos k) hp ht
  rw [Nat.pow_succ (Q ..)] at he
  exact not_le_of_gt (Nat.lt_of_mul_lt_mul_right he) hu

end A211384Rounding
#print axioms A211384Rounding.Peak.orbit_center_intersection
#print axioms A211384Rounding.Peak.orbit_center_meeting
