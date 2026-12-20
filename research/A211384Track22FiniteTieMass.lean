import A211384Track22FiniteTieSupplyDescent

/-!
# Quadratic estimates for the cumulative binary lengths
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem tie_mass_add (hu : u^2≤b^2*y) (hv : v^2≤c^2*y) :
    (u+v)^2≤(b+c)^2*y := by
  have ht := Nat.mul_le_mul hu hv
  rw [←Nat.mul_pow,show b^2*y*(c^2*y)=(b*c*y)^2 by ring] at ht
  have hh := Nat.le_of_not_lt (fun hg=>Nat.not_lt_of_ge ht
    (Nat.pow_lt_pow_left hg (by decide)))
  nlinarith

theorem tie_mass_combine (hu : u^2*r^3≤y) (hv : v^2*r≤y) :
    (u+v)^2*(r-2)≤y := by
  by_cases hr : r=0
  · simp [hr]
  have ht := Nat.mul_le_mul hu hv
  rw [show u^2*r^3*(v^2*r)=(u*v*r^2)^2 by ring,←Nat.pow_two] at ht
  have hh := Nat.le_of_not_lt (fun hg=>Nat.not_lt_of_ge ht
    (Nat.pow_lt_pow_left hg (by decide)))
  have he : (u+v)^2*r^3≤(1+r)^2*y := by
    rw [show (u+v)^2*r^3=u^2*r^3+2*(u*v*r^2)*r+v^2*r*r^2 by ring,
      show (1+r)^2*y=y+2*y*r+y*r^2 by ring]
    gcongr
  apply Nat.le_of_mul_le_mul_left _ (Nat.pow_pos (Nat.pos_of_ne_zero hr) (n:=3))
  have hl : (1+r)^2*(r-2)≤r^3 := by
    by_cases hm : r<2
    · simp [show r-2=0 by omega]
    rw [Nat.mul_sub]
    have he : (1+r)^2*r≤r^3+(1+r)^2*2 := by nlinarith
    omega
  exact Nat.le_trans (Nat.le_of_eq (by ring))
    (Nat.le_trans (Nat.mul_le_mul_right (r-2) he) (Nat.le_trans (Nat.le_of_eq (by ring))
      (Nat.mul_le_mul_right y hl)))

end A211384Rounding
#print axioms A211384Rounding.tie_mass_add
#print axioms A211384Rounding.tie_mass_combine
