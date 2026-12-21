import A211384Track22FiniteOrbitThreeMedian

/-!
# A direct bound on the lcm after cancellation at all primes
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

def orbitTriangleRange (p r s x : Nat) :=
  orbitRange (G r p (p*(s*x))) (G s p (p*(r*x))) (G s r (p*p*x))

theorem Peak.orbit_three_range (h : Peak p p (r*s*x))
    (hr : r≤p) (hs : s≤p) :
    a (p*(r*s*x))*a (r*s*x)*a (p*x)<
      orbitTriangleRange p r s x^2*(a (p*(s*x))*a (p*(r*x))*a (p*p*x)) := by
  have hi : p*p*(s*x)∣p*p*(r*s*x) := by
    rw [Nat.mul_assoc r]
    exact Nat.mul_dvd_mul_left _ (Nat.dvd_mul_left ..)
  have hj : p*p*(r*x)∣p*p*(r*s*x) := by
    rw [Nat.mul_comm r s,Nat.mul_assoc s]
    exact Nat.mul_dvd_mul_left _ (Nat.dvd_mul_left ..)
  have hl : p*(r*s*x)≤p*p*(s*x) := by
    rw [Nat.mul_assoc r,Nat.mul_assoc p p]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hr)
  have hm : p*(r*s*x)≤p*p*(r*x) := by
    rw [Nat.mul_comm r s,Nat.mul_assoc s,Nat.mul_assoc p p]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hs)
  have h₁ : Nat.gcd (a (p*(r*s*x))) (a (p*p*(s*x)))=G r p (p*(s*x))*a (p*(s*x)) :=
    by rw [←origin_triangle_gcd];congr 2 <;> ac_rfl
  have h₂ : Nat.gcd (a (p*(r*s*x))) (a (p*p*(r*x)))=G s p (p*(r*x))*a (p*(r*x)) :=
    by rw [←origin_triangle_gcd];congr 2 <;> ac_rfl
  have h₃ : Nat.gcd (a (p*p*(s*x))) (a (p*p*(r*x)))=G s r (p*p*x)*a (p*p*x) :=
    by rw [←origin_triangle_gcd];congr 2 <;> ac_rfl
  have h₄ : a (p*x)∣a (p*(s*x)) := divides (Nat.mul_dvd_mul_left _ (Nat.dvd_mul_left ..))
  have h₅ : a (p*x)∣a (p*(r*x)) := divides (Nat.mul_dvd_mul_left _ (Nat.dvd_mul_left ..))
  have h₆ : a (p*x)∣a (p*p*x) := divides (by rw [Nat.mul_assoc];exact Nat.dvd_mul_left ..)
  obtain ⟨h₇,h₈,h₉⟩ := orbit_three_take h₄ h₅ h₆ h₁.symm h₂.symm h₃.symm
  have ht := h.orbit_three_retain hi hj hl hm h₇ h₈ h₉
  rw [h₁,h₂,h₃] at ht
  have hp := h.pair.left.large
  have hz := h.base
  have hx := Nat.pos_of_mul_pos_left (by omega : 0<r*s*x)
  have hu := Nat.pos_of_mul_pos_right (by omega : 0<r*s*x)
  have hr' := Nat.pos_of_mul_pos_right hu
  have hs' := Nat.pos_of_mul_pos_left hu
  have h₀ := orbit_median_bound
    (Nat.gcd_pos_of_pos_left (Q p (p*(s*x))) (q_pos hr' (by positivity : 0<p*(s*x))))
    (Nat.gcd_pos_of_pos_left (Q p (p*(r*x))) (q_pos hs' (by positivity : 0<p*(r*x))))
    (Nat.gcd_pos_of_pos_left (Q r (p*p*x)) (q_pos hs' (by positivity : 0<p*p*x)))
  have he := Nat.mul_le_mul_right (a (p*(s*x))*a (p*(r*x))*a (p*p*x)) h₀
  apply Nat.lt_of_mul_lt_mul_left
    (a:=orbitMedian (G r p (p*(s*x))) (G s p (p*(r*x))) (G s r (p*p*x)))
  refine lt_of_le_of_lt (le_of_eq ?_) (lt_of_lt_of_le ht ?_)
  · unfold orbitMedian;ac_rfl
  unfold orbitTriangleRange G orbitMedian at *
  exact le_trans (le_of_eq (by ac_rfl)) (le_trans he (le_of_eq (by ac_rfl)))

end A211384Rounding
#print axioms A211384Rounding.Peak.orbit_three_range
