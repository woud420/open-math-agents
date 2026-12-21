import A211384Track22FiniteOrbitCenterMeet

/-!
# Bounding the entire common divisor at the lcm of the deleted factors
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

variable {l : Finset Nat}

theorem orbit_center_indices (hl : l.Nonempty) (hp : 0<p) (hz : 0<z)
    (hd : ∀ r∈l,r∣z) (hm : m=l.lcm id) (hi : ∀ r∈l, i∣p*(z/r)) :
    i∣p*(z/m) := by
  have hv : m∣z := by rw [hm];exact Finset.lcm_dvd hd
  have ht := Nat.pos_of_dvd_of_pos hv hz
  apply Nat.dvd_of_mul_dvd_mul_left ht
  rw [Nat.mul_left_comm m p,Nat.mul_div_cancel' hv,hm]
  have ha (r) (hr : r∈l) : r*i∣p*z := Nat.dvd_trans (Nat.mul_dvd_mul_left r (hi r hr))
    (by rw [Nat.mul_left_comm r p,Nat.mul_div_cancel' (hd r hr)])
  obtain ⟨r,hr⟩ := hl
  have hb := Nat.dvd_trans (Nat.dvd_mul_left i r) (ha r hr)
  have hu := Nat.pos_of_dvd_of_pos hb (Nat.mul_pos hp hz)
  have hc := Nat.div_mul_cancel hb
  have hd : l.lcm id∣p*z/i := Finset.lcm_dvd fun s hs=>
    Nat.dvd_of_mul_dvd_mul_right hu (by rw [hc];exact ha s hs)
  exact Nat.dvd_trans (Nat.mul_dvd_mul_right hd i) (dvd_of_eq hc)

theorem orbit_center_small (hl : l.Nonempty) (hp : 0<p) (hz : 0<z)
    (hd : ∀ r∈l,r∣z) (hm : m=l.lcm id)
    (ht : ∀ t, IsPrime t → ¬OrbitMeeting l (fun r=>p*(z/r)) b t) :
    orbitCommon p z l∣cofaceFree p z (z/m)*mirrorAllowance b (p*z) := by
  have hv : m∣z := by rw [hm];exact Finset.lcm_dvd hd
  have hx := Nat.div_pos (Nat.le_of_dvd hz hv) (Nat.pos_of_dvd_of_pos hv hz)
  have hu : 0<orbitCommon p z l := Nat.pos_of_dvd_of_pos (residual_dvd ..) (q_pos hp hz)
  apply orbit_center_meet (f:=fun r=>p*(z/r)) hl ?_ (Nat.mul_pos hp hx)
    (fun _=>orbit_center_indices hl hp hz hd hm) hu (positive hz)
    (fun r hr=>orbit_common_dvd hp hz hr (hd r hr)) ht
  intro r hr
  exact ⟨Nat.mul_pos hp (Nat.div_pos (Nat.le_of_dvd hz (hd r hr))
    (Nat.pos_of_dvd_of_pos (hd r hr) hz)),Nat.mul_le_mul_left _ (Nat.div_le_self ..)⟩

end A211384Rounding
#print axioms A211384Rounding.orbit_center_indices
#print axioms A211384Rounding.orbit_center_small
