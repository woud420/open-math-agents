import A211384Track22FiniteOrbitSourceWindow

/-!
# Exclusive growth at every step of a chain of earlier indices
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem orbit_source_cost (hx : 0<x) (hy : 0<y) (hp : 0<p)
    (hz : 0<z)
    (h₁ : a z^i*a (p*x)≤a (z-1)^i*a (p*y))
    (h₂ : a (z-1)^2<a z) (hi : 2≤ i) :
    a (z-1)^(i-2)<residual (cofaceFree p z y) (cofaceFree p z x) := by
  have hu := positive (Nat.mul_pos hp hx)
  have hv := positive (Nat.mul_pos hp hy)
  have h₃ := Nat.pow_lt_pow_left h₂ (by omega : i-1≠0)
  rw [←Nat.pow_mul,show 2*(i-1)=i+(i-2) by omega,Nat.pow_add] at h₃
  have h₄ := Nat.mul_lt_mul_of_pos_right h₃ (positive hz)
  rw [←Nat.pow_succ,show (i-1).succ=i by omega] at h₄
  have h₅ := Nat.lt_of_mul_lt_mul_left (show a (z-1)^i*(a (z-1)^(i-2)*a z*a (p*x))<
      a (z-1)^i*a (p*y) from lt_of_eq_of_lt (by ac_rfl) (lt_of_lt_of_le
      (Nat.mul_lt_mul_of_pos_right h₄ hu) h₁))
  have h₆ := (residual_spec hv).mp (show cofaceFree p z y∣
      residual (cofaceFree p z y) (cofaceFree p z x)*cofaceFree p z x from
    (residual_spec (coface_free_pos hp hy)).mp (Nat.dvd_refl _))
  have h₇ := Nat.le_of_dvd (Nat.mul_pos (Nat.mul_pos
    (Nat.pos_of_dvd_of_pos (residual_dvd ..) (coface_free_pos hp hy))
    (coface_free_pos hp hx)) (positive hz)) h₆
  have h₈ := Nat.le_of_dvd hu (residual_dvd (a (p*x)) (a z))
  apply Nat.lt_of_mul_lt_mul_right (a:=a z*a (p*x))
  exact Nat.lt_of_le_of_lt (Nat.le_of_eq (by ac_rfl)) (Nat.lt_of_lt_of_le h₅
    (Nat.le_trans h₇ (Nat.le_trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ h₈))
      (Nat.le_of_eq (by ac_rfl)))))

end A211384Rounding
#print axioms A211384Rounding.orbit_source_cost
