import A211384Track22FiniteOrbitMixedRetain

/-!
# Charging the lcm of three common quotients with different sides
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

def orbitMixedRange (p q r s x : Nat) :=
  orbitRange (G r q (p*(s*x))) (G s q (p*(r*x))) (G s r (p*q*x))

theorem Peak.orbit_mixed_bridge (h : Peak p q (r*s*x))
    (hr : 1<r) (hs : 1<s) (hh : a (r*s*x-1)<2*(slots p q (r*s*x)+1)) :
    a (r*s*x-1)*a (r*s*x)*(a (p*q*(s*x))*a (p*q*(r*x)))*a (p*x)<
      3*a (q*(r*s*x))*(orbitMixedRange p q r s x^2*
        (a (p*(s*x))*a (p*(r*x))*a (p*q*x))) := by
  have hi : p*q*(s*x)∣p*q*(r*s*x) := by
    rw [Nat.mul_assoc r]
    exact Nat.mul_dvd_mul_left _ (Nat.dvd_mul_left ..)
  have hj : p*q*(r*x)∣p*q*(r*s*x) := by
    rw [Nat.mul_comm r s,Nat.mul_assoc s]
    exact Nat.mul_dvd_mul_left _ (Nat.dvd_mul_left ..)
  have hq := h.pair.right.large
  have hp := h.pair.left.large
  have hz := h.base
  have hx := Nat.pos_of_mul_pos_left (by omega : 0<r*s*x)
  have hl : p*q*(s*x)<p*q*(r*s*x) := by
    rw [Nat.mul_assoc r]
    exact Nat.mul_lt_mul_of_pos_left (lt_index hr (by positivity)) (by positivity)
  have hm : p*q*(r*x)<p*q*(r*s*x) := by
    rw [Nat.mul_comm r s,Nat.mul_assoc s]
    exact Nat.mul_lt_mul_of_pos_left (lt_index hs (by positivity)) (by positivity)
  have h₁ : Nat.gcd (a (p*(r*s*x))) (a (p*q*(s*x)))=G r q (p*(s*x))*a (p*(s*x)) :=
    by rw [←origin_triangle_gcd];congr 2 <;> ac_rfl
  have h₂ : Nat.gcd (a (p*(r*s*x))) (a (p*q*(r*x)))=G s q (p*(r*x))*a (p*(r*x)) :=
    by rw [←origin_triangle_gcd];congr 2 <;> ac_rfl
  have h₃ : Nat.gcd (a (p*q*(s*x))) (a (p*q*(r*x)))=G s r (p*q*x)*a (p*q*x) :=
    by rw [←origin_triangle_gcd];congr 2 <;> ac_rfl
  have h₄ : a (p*x)∣a (p*(s*x)) := divides (Nat.mul_dvd_mul_left _ (Nat.dvd_mul_left ..))
  have h₅ : a (p*x)∣a (p*(r*x)) := divides (Nat.mul_dvd_mul_left _ (Nat.dvd_mul_left ..))
  have h₆ : a (p*x)∣a (p*q*x) := divides (by rw [Nat.mul_comm p q,Nat.mul_assoc];exact Nat.dvd_mul_left ..)
  obtain ⟨h₇,h₈,h₉⟩ := orbit_three_take h₄ h₅ h₆ h₁.symm h₂.symm h₃.symm
  have ht := h.orbit_mixed_retain hh hi hj hl hm (by positivity) (by positivity) h₇ h₈ h₉
  rw [h₁,h₂,h₃] at ht
  have hu := Nat.pos_of_mul_pos_right (by omega : 0<r*s*x)
  have hr' := Nat.pos_of_mul_pos_right hu
  have hs' := Nat.pos_of_mul_pos_left hu
  have h₀ := orbit_median_bound
    (Nat.gcd_pos_of_pos_left (Q q (p*(s*x))) (q_pos hr' (by positivity : 0<p*(s*x))))
    (Nat.gcd_pos_of_pos_left (Q q (p*(r*x))) (q_pos hs' (by positivity : 0<p*(r*x))))
    (Nat.gcd_pos_of_pos_left (Q r (p*q*x)) (q_pos hs' (by positivity : 0<p*q*x)))
  have he := Nat.mul_le_mul_right (a (p*(s*x))*a (p*(r*x))*a (p*q*x)) h₀
  apply Nat.lt_of_mul_lt_mul_left
    (a:=orbitMedian (G r q (p*(s*x))) (G s q (p*(r*x))) (G s r (p*q*x)))
  refine lt_of_le_of_lt (le_of_eq ?_) (lt_of_lt_of_le ht ?_)
  · unfold orbitMedian;ac_rfl
  unfold orbitMixedRange G orbitMedian at *
  exact le_trans (le_of_eq (by ac_rfl)) (le_trans (Nat.mul_le_mul_left (3*a (q*(r*s*x))) he) (le_of_eq (by ac_rfl)))

end A211384Rounding
#print axioms A211384Rounding.Peak.orbit_mixed_bridge
