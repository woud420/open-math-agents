import A211384Track22OrbitJunctionLow

/-!
# At two unchanged quotients the lower pair has an exact integer ratio
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem orbit_junction_ratio (hj : 0<j) (hl : d=t*j+k)
    (hs : a (2*d)=a (t*q)+1) (hu : Q 2 (t*j)=Q 2 d) (hv : Q t (2*j)=Q t q)
    (ht : 0<t) :
    ∃ w, 0<w ∧ Q 2 j=w*Q 2 d ∧ Q t j=w*Q t q := by
  have hc : Nat.Coprime (Q t q) (Q 2 d) := by
    have ha : Nat.gcd (Q t q) (Q 2 d) ∣ a (t*q) := by
      rw [←quot]
      exact Nat.dvd_trans (Nat.gcd_dvd_left ..) (Nat.dvd_mul_right ..)
    have hb : Nat.gcd (Q t q) (Q 2 d) ∣ a (2*d) := by
      rw [←quot]
      exact Nat.dvd_trans (Nat.gcd_dvd_right ..) (Nat.dvd_mul_right ..)
    have hv' := Nat.dvd_sub hb ha
    rw [hs,Nat.add_sub_cancel_left] at hv'
    exact Nat.eq_one_of_dvd_one hv'
  have hb : Q 2 d*Q t j=Q t q*Q 2 j := by
    rw [←hu,←hv,←q_mul ht hj,←q_mul (by decide : 0<2) hj,Nat.mul_comm 2 t]
  have hd := Nat.mul_pos ht hj
  have hx : Q 2 d ∣ Q 2 j :=
    hc.symm.dvd_of_dvd_mul_left (by rw [←hb]; exact Nat.dvd_mul_right ..)
  obtain ⟨w,hw⟩ := hx
  have hh := q_pos (by decide : 0<2) hj
  have hw' := Nat.pos_of_mul_pos_left (show 0<Q 2 d*w by omega)
  rw [hw,Nat.mul_left_comm (Q t q)] at hb
  refine ⟨w,hw',by rw [hw,Nat.mul_comm],?_⟩
  rw [Nat.mul_comm w]
  exact Nat.eq_of_mul_eq_mul_left (q_pos (by decide) (by omega)) hb

end A211384Rounding
#print axioms A211384Rounding.orbit_junction_ratio
