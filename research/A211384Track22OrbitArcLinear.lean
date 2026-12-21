import A211384Track22OrbitArcPowers

/-!
# The quotient becomes completely multiplicative on the divisor lattice
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem orbit_arc_linear (ho : ¬2∣d) (hd : 1<d) (hx : 1<x)
    (h : Prior n) (hn : d*(d*x)<n) (he : Q d (d*x)=Q d x)
    (hu : u ∣ d) (hv : v ∣ d) (hu' : 1<u) (hv' : 0<v) :
    Q (u*v) x=Q u x*Q v x := by
  obtain ⟨t,ht⟩ := hu
  have hb := (orbit_arc_power_step ho hd hx h hn he ht hu').1
  have hu₁ := Nat.le_of_dvd (by omega : 0<d) (by exact ⟨t,ht⟩ : u ∣ d)
  have h₀ : u*(d*x)<n := Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ hu₁) hn
  have hu₂ : ¬2∣u := fun hh => ho (by rw [ht];exact Nat.dvd_mul_right_of_dvd hh _)
  obtain ⟨w,hw⟩ := hv
  have h₁ : w*(v*x)=d*x := by rw [←Nat.mul_assoc,Nat.mul_comm w,←hw]
  have h₂ := Nat.pos_of_mul_pos_left (by omega : 0<v*w)
  have h₃ := Nat.le_mul_of_pos_left x hv'
  have h₄ := Nat.le_mul_of_pos_left (v*x) h₂
  have h₅ := h.row (by omega : 0<u) h₂ (by omega : 1<v*x) (.inl hu₂)
    (by rw [h₁];exact h₀)
  rw [h₁,hb] at h₅
  have h₆ := h.row (by omega : 0<u) hv' hx (.inl hu₂)
    (Nat.lt_of_le_of_lt (Nat.mul_le_mul_left _ (by omega : v*x≤d*x)) h₀)
  rw [q_mul hv' (by omega),Nat.le_antisymm h₅ h₆]

theorem orbit_arc_power (ho : ¬2∣d) (hd : 1<d) (hx : 1<x)
    (h : Prior n) (hn : d*(d*x)<n) (he : Q d (d*x)=Q d x)
    (hr : 1<r) (hk : r^k ∣ d) : Q (r^k) x=Q r x^k := by
  induction k with
  | zero =>
    rw [Nat.pow_zero,Nat.pow_zero,Q,Nat.one_mul,Nat.div_self (positive (by omega : 0<x))]
  | succ k ih =>
    rw [Nat.pow_succ'] at hk
    rw [Nat.pow_succ',Nat.pow_succ',orbit_arc_linear ho hd hx h hn he
      (Nat.dvd_trans (Nat.dvd_mul_right ..) hk) (Nat.dvd_trans (Nat.dvd_mul_left ..) hk) hr
      (Nat.pow_pos (by omega)),ih (Nat.dvd_trans (Nat.dvd_mul_left ..) hk)]

end A211384Rounding
#print axioms A211384Rounding.orbit_arc_linear
#print axioms A211384Rounding.orbit_arc_power
