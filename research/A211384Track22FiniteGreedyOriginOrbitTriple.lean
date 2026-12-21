import A211384Track22FiniteGreedyOriginOrbitDelete

/-!
# Every upper collision is detected by a proper mixed face at the two-prime deletion
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

def originOrbitDiagonal (p z i j : Nat) := G p (z/i) (p*Nat.gcd i j)
def originOrbitSlope (p z i j : Nat) := riseNum p (z/j) (p*Nat.gcd i j)

theorem origin_orbit_shift (hp : 0<p) (hz : 0<z) (hi : i∈originCaps p z)
    (hj : j∈originCaps p z) (hn : j≠i) :
    originOrbitMeet p i j ∣ originOrbitDiagonal p z i j*originOrbitSlope p z i j := by
  have hx := (origin_orbit_delete hz hi hj hn).1
  have hd := origin_orbit_delete_lower hp hz hi hj hn
  let x := Nat.gcd i j
  have hx' := Nat.mul_pos hp (Nat.gcd_pos_of_pos_left j ((origin_caps_iff hz).mp hi).1.1.1)
  have hs := Nat.zero_lt_of_lt ((origin_caps_iff hz).mp hj).1.2.large
  have hh : Q p (p*i)∣Q p (p*x)*originOrbitSlope p z i j := by
    rw [originOrbitSlope,riseNum,Nat.mul_comm (Q p (p*x))]
    have h₀ : p*i=z/j*(p*x) := by
      rw [Nat.mul_left_comm,show z/j*x=i from hx.symm]
    rw [h₀]
    exact (residual_spec (q_pos hp (Nat.mul_pos hs hx'))).mp (Nat.dvd_refl _)
  rw [originOrbitDiagonal, G,←Nat.gcd_mul_right]
  exact Nat.dvd_gcd (Nat.dvd_trans (Nat.gcd_dvd_right ..) hh)
    (Nat.dvd_trans (Nat.gcd_dvd_left ..) (Nat.dvd_mul_right_of_dvd hd _))

theorem origin_orbit_diagonal_prior (h : Peak p p z) (hi : i∈originCaps p z)
    (hj : j∈originCaps p z) (hn : j≠i) :
    originOrbitDiagonal p z i j ≤ H p (z/i) (p*Nat.gcd i j) ∧
    H p (z/i) (p*Nat.gcd i j) ≤ originOrbitBill p (z/i) (p*Nat.gcd i j) := by
  have hp := h.pair.left
  have hp' := Nat.zero_lt_of_lt hp.large
  have hz := Nat.zero_lt_of_lt h.base
  obtain ⟨⟨hi',hr⟩,hn'⟩ := (origin_caps_iff hz).mp hi
  have hj' := ((origin_caps_iff hz).mp hj).1.1
  have hx := (origin_orbit_delete hz hi hj hn).2.1
  have hk : 1<p*Nat.gcd i j := lt_of_lt_of_le hp.large (Nat.le_mul_of_pos_right _
    (Nat.gcd_pos_of_pos_left _ hi'.1))
  apply origin_orbit_bill_bounds h.before hp hr (fun he=>hn' (he ▸ Nat.dvd_refl _)) hk
  rw [show p*(z/i)*(p*Nat.gcd i j)=p*p*(z/i*Nat.gcd i j) by ac_rfl,←hx]
  exact Nat.mul_lt_mul_of_pos_left hj'.2.1 (Nat.mul_pos hp' hp')

end A211384Rounding
#print axioms A211384Rounding.origin_orbit_shift
#print axioms A211384Rounding.origin_orbit_diagonal_prior
