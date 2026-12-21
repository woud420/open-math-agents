import A211384Track22OrbitSeam

/-!
# The small discrepancy forces both quotients and the exact greedy modulus
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem orbit_seam_coprime (hs : a (2*d) = a (t*q)+1) :
    Nat.Coprime (Q 2 d) (Q t q) := by
  have ha : Nat.gcd (Q 2 d) (Q t q) ∣ a (t*q) := by
    rw [←quot]
    exact Nat.dvd_trans (Nat.gcd_dvd_right ..) (Nat.dvd_mul_right ..)
  have hb : Nat.gcd (Q 2 d) (Q t q) ∣ a (2*d) := by
    rw [←quot]
    exact Nat.dvd_trans (Nat.gcd_dvd_left ..) (Nat.dvd_mul_right ..)
  have hv := Nat.dvd_sub hb ha
  rw [hs,Nat.add_sub_cancel_left] at hv
  exact Nat.eq_one_of_dvd_one hv

theorem orbit_seam_flat (hx : x ≤ d) (hy : 0 < y) (ht : 1 < t)
    (he : 2*x=t*y) (hl : 2*d=t*q+1) (hs : a (2*d)=a (2*d-1)+1)
    (ha : a q=a y+1) (hf : Q 2 d*(a d-a x)=Q t q+1) :
    Q 2 x=Q 2 d ∧ Q t y=Q t q ∧ a (2*x)=Nat.lcm (a x) (a y) := by
  rw [hl,Nat.add_sub_cancel] at hs
  have hu := orbit_seam_coprime (by rw [hl];exact hs : a (2*d)=a (t*q)+1)
  have hp := positive hy
  have hj : Q 2 d*a x=Q t q*a y := by
    have hg : Q 2 d*(a d-a x)+Q 2 d*a x = Q t q+1+Q t q*a y := by
      rw [← Nat.mul_add,Nat.sub_add_cancel (term_mono hx),quot,hl,hs,
        ←quot t q,ha,Nat.mul_succ]
      omega
    omega
  have hh := Nat.lcm_dvd (divides (Nat.dvd_mul_left x 2))
    (divides (show y ∣ 2*x by rw [he]; exact Nat.dvd_mul_left ..))
  have hv : Q t q*a y ∣ Nat.lcm (a x) (a y) := by
    obtain ⟨w,hw⟩ := Nat.dvd_lcm_left (a x) (a y)
    obtain ⟨z,hz⟩ := Nat.dvd_lcm_right (a x) (a y)
    have h₁ : Q t q*w=Q 2 d*z := by
      apply Nat.eq_of_mul_eq_mul_left hp
      rw [← Nat.mul_assoc,Nat.mul_comm (a y),←hj,Nat.mul_assoc,←hw,
        Nat.mul_left_comm (a y),←hz]
    obtain ⟨r,hr⟩ := hu.symm.dvd_of_dvd_mul_right
      (show Q t q ∣ z*Q 2 d by rw [Nat.mul_comm,←h₁]; exact Nat.dvd_mul_right ..)
    exact ⟨r,by rw [hz,hr,Nat.mul_left_comm,Nat.mul_assoc]⟩
  have htop : a (2*x) < 2*(Q t q*a y) := by
    have h₁ := Nat.mul_lt_mul_of_pos_left (show y<q by
      apply Nat.lt_of_not_ge
      intro hh'
      have := term_mono hh'
      omega) (by omega : 0 < t)
    have hg := gap (Nat.le_of_lt h₁)
    have hm := Nat.le_mul_of_pos_right (Q t q) hp
    rw [←quot t q,ha,Nat.mul_succ,←he] at hg
    omega
  obtain ⟨z,hz⟩ := Nat.dvd_trans hv hh
  have hi := lt_index ht hy
  have hpos := positive (by omega : 0 < 2*x)
  have hk : z=1 := by
    by_cases hb : 2≤z
    · have := Nat.mul_le_mul_left (Q t q*a y) hb
      rw [Nat.mul_comm _ 2,←hz] at this
      omega
    by_cases hb' : z=0
    · rw [hb',Nat.mul_zero] at hz
      omega
    omega
  rw [hk,Nat.mul_one] at hz
  refine ⟨Nat.eq_of_mul_eq_mul_right (positive (by omega : 0<x)) ?_,
    Nat.eq_of_mul_eq_mul_right hp ?_,Nat.dvd_antisymm (by rw [hz];exact hv) hh⟩
  · rw [quot,hj,hz]
  rw [quot,←he,hz]

end A211384Rounding
#print axioms A211384Rounding.orbit_seam_coprime
#print axioms A211384Rounding.orbit_seam_flat
