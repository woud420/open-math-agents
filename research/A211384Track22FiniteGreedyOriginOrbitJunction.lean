import A211384Track22FiniteGreedyOriginOrbitHot

/-!
# Each incomparable pair first meets on the mixed face for p and the omitted prime
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem origin_orbit_jump (hp : IsPrime p) (hu : u∣p*x) (hn : ¬u∣x) :
    p∣u := by
  by_contra he
  exact hn ((hp.coprime_of_not_dvd he).symm.dvd_of_dvd_mul_left hu)

theorem origin_orbit_lcm (hp : IsPrime p) (hr : IsPrime r) (hn : ¬p∣r)
    (hu : u∣r*x) (hu' : ¬u∣x) (hv : v∣p*x) (hv' : ¬v∣x) :
    ∃ y,y∣x ∧ Nat.lcm u v=p*r*y ∧ u∣r*y ∧ v∣p*y ∧ ¬p∣x/y ∧ ¬r∣x/y := by
  have hp' := Nat.zero_lt_of_lt hp.large
  have hr' := Nat.zero_lt_of_lt hr.large
  have hh := hp.coprime_of_not_dvd hn
  have hd : p*r∣Nat.lcm u v := hh.mul_dvd_of_dvd_of_dvd
    (Nat.dvd_trans (origin_orbit_jump hp hv hv') (Nat.dvd_lcm_right ..))
    (Nat.dvd_trans (origin_orbit_jump hr hu hu') (Nat.dvd_lcm_left ..))
  obtain ⟨y,hy⟩ := hd
  have hx : y∣x := by
    apply Nat.dvd_of_mul_dvd_mul_left (Nat.mul_pos hp' hr')
    rw [←hy]
    exact Nat.lcm_dvd (Nat.dvd_trans hu (by rw [Nat.mul_assoc];exact Nat.dvd_mul_left ..))
      (Nat.dvd_trans hv (by rw [Nat.mul_comm p r,Nat.mul_assoc];exact Nat.dvd_mul_left ..))
  obtain ⟨z,hz⟩ := hx
  have hv'' : ¬v∣r*x := by
    intro hd
    have hh' := Nat.dvd_gcd hv hd
    rw [Nat.gcd_mul_right,hh.gcd_eq_one,Nat.one_mul] at hh'
    exact hv' hh'
  have hu'' : ¬u∣p*x := by
    intro hd
    have hh' := Nat.dvd_gcd hd hu
    rw [Nat.gcd_mul_right,hh.gcd_eq_one,Nat.one_mul] at hh'
    exact hu' hh'
  have he : ¬p∣z := by
    intro hd
    apply hv''
    apply Nat.dvd_trans (Nat.dvd_lcm_right ..)
    rw [hy,hz,show p*r*y=r*y*p by ac_rfl,←Nat.mul_assoc r]
    exact Nat.mul_dvd_mul_left _ hd
  have hf : ¬r∣z := by
    intro hd
    apply hu''
    apply Nat.dvd_trans (Nat.dvd_lcm_left ..)
    rw [hy,hz,show p*r*y=p*y*r by ac_rfl,←Nat.mul_assoc p]
    exact Nat.mul_dvd_mul_left _ hd
  have hy' : 0<y := by
    by_contra! h
    rw [show y=0 by omega,Nat.zero_mul] at hz
    rw [hz] at hu'
    exact hu' (Nat.dvd_zero _)
  refine ⟨y,⟨z,hz⟩,hy,?_,?_,by
    rw [hz,Nat.mul_div_cancel_left _ hy']
    exact ⟨he,hf⟩⟩
  · have hd := Nat.dvd_gcd (Nat.dvd_lcm_left u v) hu
    rw [hy,hz,show p*r*y=p*(r*y) by ac_rfl,show r*(y*z)=z*(r*y) by ac_rfl,
      Nat.gcd_mul_right,(hp.coprime_of_not_dvd he).gcd_eq_one,Nat.one_mul] at hd
    exact hd
  have hd := Nat.dvd_gcd (Nat.dvd_lcm_right u v) hv
  rw [hy,hz,show p*r*y=r*(p*y) by ac_rfl,show p*(y*z)=z*(p*y) by ac_rfl,
    Nat.gcd_mul_right,(hr.coprime_of_not_dvd hf).gcd_eq_one,Nat.one_mul] at hd
  exact hd

end A211384Rounding
#print axioms A211384Rounding.origin_orbit_jump
#print axioms A211384Rounding.origin_orbit_lcm
