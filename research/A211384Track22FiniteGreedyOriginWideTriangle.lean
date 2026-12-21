import A211384Track22FiniteGreedyOriginWideGcd

/-!
# The three exact excesses at the top cofactors
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

def originTriangle (p r s x : Nat) :=
  G r p (p*(s*x))*G s p (p*(r*x))*G s r (p*p*x)

theorem origin_triangle_gcd (p r x : Nat) :
    Nat.gcd (a (r*x)) (a (p*x))=G r p x*a x := by
  rw [←quot r x,←quot p x,Nat.gcd_mul_right,G]

theorem Peak.origin_triangle (h : Peak p p (r*s*x))
    (hr : r≤p) (hs : s≤p) :
    a (p*(r*s*x))*a (r*s*x)<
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
  have ht := h.origin_wide_gcd hi hj hl hm
  have h₁ : Nat.gcd (a (p*(r*s*x))) (a (p*p*(s*x)))=G r p (p*(s*x))*a (p*(s*x)) :=
    by rw [←origin_triangle_gcd];congr 2 <;> ac_rfl
  have h₂ : Nat.gcd (a (p*(r*s*x))) (a (p*p*(r*x)))=G s p (p*(r*x))*a (p*(r*x)) :=
    by rw [←origin_triangle_gcd];congr 2 <;> ac_rfl
  have h₃ : Nat.gcd (a (p*p*(s*x))) (a (p*p*(r*x)))=G s r (p*p*x)*a (p*p*x) :=
    by rw [←origin_triangle_gcd];congr 2 <;> ac_rfl
  rw [h₁,h₂,h₃] at ht
  exact lt_of_lt_of_eq ht (by unfold originTriangle;ac_rfl)

end A211384Rounding
#print axioms A211384Rounding.origin_triangle_gcd
#print axioms A211384Rounding.Peak.origin_triangle
