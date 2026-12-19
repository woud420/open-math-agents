import A211384Track22BendPower

/-!
# The product bound forced by a shared charge and two resets
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}


theorem four_times (x y : Nat) : 4*(x*y)≤(x+y)*(x+y) := by
  have go (a b : Nat) (hab : b≤a) : 4*(a*b)≤(a+b)*(a+b) := by
    have h := Nat.mul_le_mul_right (a-b) hab
    rw [Nat.mul_sub,Nat.mul_sub,Nat.mul_comm b a] at h
    have := Nat.mul_le_mul_left a hab
    have := Nat.mul_le_mul_right b hab
    rw [Nat.add_mul,Nat.mul_add,Nat.mul_add,Nat.mul_comm b a]
    omega
  rcases Nat.le_total y x with hh|hh
  · exact go _ _ hh
  rw [Nat.mul_comm x y,Nat.add_comm x y]
  exact go _ _ hh

theorem share_square (hu : 0<u) (hv : 0<v)
    (hs : d*(x*v+u*y)≤c*(u*v)) :
    4*(d*d)*(x*y)≤c*c*(u*v) := by
  have h₁ := Nat.mul_le_mul_left (d*d) (four_times (x*v) (u*y))
  have h₂ := Nat.mul_self_le_mul_self hs
  rw [Nat.mul_mul_mul_comm d,Nat.mul_mul_mul_comm c] at h₂
  apply Nat.le_of_mul_le_mul_right _ (Nat.mul_pos hu hv)
  refine Nat.le_trans (Nat.le_of_eq ?_) (Nat.le_trans h₁ (Nat.le_trans h₂ (Nat.le_of_eq ?_)))
    <;> ac_rfl

theorem Crossing.shared_product (h : Crossing p q z) (hs : share p q z b) :
    4*(G p q z*G p q z)*((K p z*b)*(K q z*b)) ≤
      (G p q z-T p q z)*(G p q z-T p q z)*(a (p*(z-1))*a (q*(z-1))) := by
  have hz := h.hz
  apply share_square (positive (Nat.mul_pos (by have := h.hp;omega) (by omega)))
    (positive (Nat.mul_pos (by have := h.hq;omega) (by omega)))
  exact Nat.le_trans (Nat.mul_le_mul_left _ (Nat.add_le_add
    (Nat.mul_le_mul_right _ (Nat.le_add_left ..)) (Nat.mul_le_mul_left _ (Nat.le_add_left ..)))) hs

end A211384Rounding
#print axioms A211384Rounding.four_times
#print axioms A211384Rounding.share_square
#print axioms A211384Rounding.Crossing.shared_product
