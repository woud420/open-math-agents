import A211384Track22OrbitInsetFree
import A211384Track22PowerBack
import A211384Track22PrimeOrigin

/-!
# Exact charge at the top of a two-prime rectangle
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem orbit_layer_pitch (hp : IsPrime p) (hr : IsPrime r) (hx : 0 < x)
    (hc : cover p r (r*x)) :
    K p (r*x) = residual (Q p x) (Q r x) :=
  Nat.dvd_antisymm (pitch_cover hp (by have := hr.large; omega) hx hc)
    (residual_into_pitch hp.large hr.large hx)

theorem orbit_layer_row (hp : IsPrime p) (hr : IsPrime r) (hx : 0 < x)
    (hc : cover p r (r*x)) :
    Q p (r*x)*G p r x = multiplier (p*(r*x))*Q p x := by
  have h₀ := Nat.mul_pos (by have := hr.large;omega : 0 < r) hx
  have he : Q p (r*x) = multiplier (p*(r*x))*K p (r*x) := by
    apply Nat.eq_of_mul_eq_mul_right (positive h₀)
    rw [quot,Nat.mul_assoc,pitch hp.large h₀,
      multiplier_eq (Nat.mul_pos (by have := hp.large;omega) h₀)]
  rw [he,orbit_layer_pitch hp hr hx hc,Nat.mul_assoc,G,residual_mul]

theorem orbit_layer_cover (hp : IsPrime p) (hr : IsPrime r) (k : Nat) :
    cover p r (r*p^k) := by
  intro d hd he
  by_cases h : r ∣ d
  · exact .inr h
  have ht := (hr.coprime_of_not_dvd h).symm.dvd_of_dvd_mul_left he
  rcases hp.power_cover p k d hd ht with hu | hu <;> exact .inl hu

theorem orbit_layer_power (hp : IsPrime p) (hr : IsPrime r) (k : Nat) :
    Q p (r*p^k)*G p r (p^k) =
      multiplier (p*(r*p^k))*multiplier (p*p^k) := by
  have hx := Nat.pow_pos (by have := hp.large;omega : 0 < p) (n:=k)
  rw [orbit_layer_row hp hr hx (orbit_layer_cover hp hr k)]
  have he : Q p (p^k) = multiplier (p*p^k) := by
    rw [multiplier,power_modulus hp];rfl
  rw [he]

end A211384Rounding
#print axioms A211384Rounding.orbit_layer_pitch
#print axioms A211384Rounding.orbit_layer_row
#print axioms A211384Rounding.orbit_layer_cover
#print axioms A211384Rounding.orbit_layer_power
