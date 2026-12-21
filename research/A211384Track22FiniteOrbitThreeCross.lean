import A211384Track22FiniteOrbitThreePeak

/-!
# The two upper deletions leave a full factor at the intersection
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem Peak.orbit_three_cross (h : Peak p p (r*s*x))
    (hr : r≤p) (hs : s≤p) :
    a (p*(r*s*x))*a (r*s*x)*a (p*x)<
      originTriangle p r s x*(a (p*(s*x))*a (p*(r*x))*a (p*p*x)) := by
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
  have ht := h.orbit_three_peak hi hj hl hm
    (Nat.mul_dvd_mul_left p (Nat.dvd_mul_left x (r*s)))
    (by
      rw [Nat.mul_assoc p p]
      exact Nat.mul_dvd_mul_left _ (Nat.dvd_trans (Nat.dvd_mul_left x s) (Nat.dvd_mul_left ..)))
    (by
      rw [Nat.mul_assoc p p]
      exact Nat.mul_dvd_mul_left _ (Nat.dvd_trans (Nat.dvd_mul_left x r) (Nat.dvd_mul_left ..)))
  have h₁ : Nat.gcd (a (p*(r*s*x))) (a (p*p*(s*x)))=G r p (p*(s*x))*a (p*(s*x)) :=
    by rw [←origin_triangle_gcd];congr 2 <;> ac_rfl
  have h₂ : Nat.gcd (a (p*(r*s*x))) (a (p*p*(r*x)))=G s p (p*(r*x))*a (p*(r*x)) :=
    by rw [←origin_triangle_gcd];congr 2 <;> ac_rfl
  have h₃ : Nat.gcd (a (p*p*(s*x))) (a (p*p*(r*x)))=G s r (p*p*x)*a (p*p*x) :=
    by rw [←origin_triangle_gcd];congr 2 <;> ac_rfl
  rw [h₁,h₂,h₃] at ht
  exact lt_of_lt_of_eq ht (by unfold originTriangle;ac_rfl)

end A211384Rounding
#print axioms A211384Rounding.Peak.orbit_three_cross
