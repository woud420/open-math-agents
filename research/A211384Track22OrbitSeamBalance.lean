import A211384Track22OrbitSeamDivisor

/-!
# Balancing the increments at arbitrary earlier divisors of consecutive indices
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem orbit_seam_balance {L U : Nat} (hx : x ≤ d) (hy : y ≤ q)
    (hs : L*a d=U*a q+1) :
    L*(a d-a x)+L*a x=U*(a q-a y)+1+U*a y := by
  rw [←Nat.mul_add,Nat.sub_add_cancel (term_mono hx),hs,
    Nat.add_right_comm (U*_),←Nat.mul_add,Nat.sub_add_cancel (term_mono hy)]

theorem orbit_seam_balanced {L U : Nat} (hx : x ≤ d) (hy : y ≤ q)
    (hs : L*a d=U*a q+1) (hb : b ∣ L*a x) (hc : b ∣ U*a y)
    (hf : L*(a d-a x) < U*(a q-a y)+1+b)
    (hg : U*(a q-a y)+1 < L*(a d-a x)+b) :
    L*a x=U*a y ∧ L*(a d-a x)=U*(a q-a y)+1 := by
  have hh := orbit_seam_balance hx hy hs
  have hl : L*a x=U*a y := by
    rcases Nat.lt_trichotomy (L*a x) (U*a y) with h|h|h
    · have := Nat.le_of_dvd (Nat.sub_pos_of_lt h) (Nat.dvd_sub hc hb)
      omega
    · exact h
    have := Nat.le_of_dvd (Nat.sub_pos_of_lt h) (Nat.dvd_sub hb hc)
    omega
  exact ⟨hl,by omega⟩

theorem orbit_seam_form {L U : Nat} (hx : 0 < x)
    (hs : L*a d=U*a q+1) (hm : L*a x=U*a y) :
    a x=U*Nat.gcd (a x) (a y) ∧ a y=L*Nat.gcd (a x) (a y) := by
  have hcp : Nat.Coprime L U := by
    have ha := Nat.dvd_mul_right_of_dvd (Nat.gcd_dvd_left L U) (a d)
    have hb := Nat.dvd_mul_right_of_dvd (Nat.gcd_dvd_right L U) (a q)
    have hc := Nat.dvd_sub ha hb
    rw [hs,Nat.add_sub_cancel_left] at hc
    exact Nat.eq_one_of_dvd_one hc
  obtain ⟨w,hw⟩ := hcp.symm.dvd_of_dvd_mul_left
    (show U ∣ L*a x by rw [hm];exact Nat.dvd_mul_right ..)
  have hU : 0<U := by
    have hL := Nat.pos_of_mul_pos_right (by omega : 0<L*a d)
    have := Nat.mul_pos hL (positive hx)
    exact Nat.pos_of_mul_pos_right (by omega : 0<U*a y)
  have hz : a y=L*w := by
    apply Nat.eq_of_mul_eq_mul_left hU
    rw [←hm,hw,Nat.mul_left_comm]
  rw [hw,hz,Nat.gcd_mul_right,show Nat.gcd U L=1 from hcp.symm,Nat.one_mul]
  exact ⟨rfl,rfl⟩

end A211384Rounding
#print axioms A211384Rounding.orbit_seam_balance
#print axioms A211384Rounding.orbit_seam_balanced
#print axioms A211384Rounding.orbit_seam_form
