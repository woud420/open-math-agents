import A211384Track22FiniteTieMassDescent

/-!
# A cubic telescope for cofactor steps of six
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem tie_cube_cross (hu : u^3≤x^3*y) (hv : v^3≤z^3*y) :
    u^2*v≤x^2*z*y := by
  have ht := Nat.mul_le_mul (Nat.pow_le_pow_left hu 2) hv
  rw [show (u^3)^2*v^3=(u^2*v)^3 by ring,show (x^3*y)^2*(z^3*y)=(x^2*z*y)^3 by ring] at ht
  exact Nat.le_of_not_lt (fun hg=>Nat.not_lt_of_ge ht (Nat.pow_lt_pow_left hg (by decide)))

theorem tie_cube_add (hu : u^3≤x^3*y) (hv : v^3≤z^3*y) :
    (u+v)^3≤(x+z)^3*y := by
  have h₁ := tie_cube_cross hu hv
  have h₂ := tie_cube_cross hv hu
  nlinarith

theorem tie_cube_combine (hu : u^3*r^4≤y) (hv : (2*v)^3*r≤y) :
    (2*(u+v))^3*(r-6)≤y := by
  by_cases hr : r≤6
  · simp [show r-6=0 by omega]
  have hu' : (2*u*r^4)^3≤2^3*(y*(r^4)^2) := by
    rw [show (2*u*r^4)^3=2^3*((u^3*r^4)*(r^4)^2) by ring]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hu)
  have hv' : (2*v*r^4)^3≤r^3*(y*(r^4)^2) := by
    rw [show (2*v*r^4)^3=r^3*((2*v)^3*r*(r^4)^2) by ring]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hv)
  have ht := tie_cube_add hu' hv'
  rw [show (2*u*r^4+2*v*r^4)^3=(2*(u+v))^3*r^4*(r^4)^2 by ring,
    ←Nat.mul_assoc] at ht
  have hv := Nat.le_of_mul_le_mul_right ht (Nat.pow_pos (Nat.pow_pos (by omega)))
  have he : (2+r)^3*(r-6)≤r^4 := by
    rw [Nat.mul_sub]
    have hh : (2+r)^3*r≤r^4+(2+r)^3*6 := by nlinarith
    omega
  apply Nat.le_of_mul_le_mul_left _ (Nat.pow_pos (by omega : 0<r) (n:=4))
  exact Nat.le_trans (Nat.le_of_eq (by ring))
    (Nat.le_trans (Nat.mul_le_mul_right (r-6) hv) (Nat.le_trans (Nat.le_of_eq (by ring))
      (Nat.mul_le_mul_right y he)))

end A211384Rounding
#print axioms A211384Rounding.tie_cube_cross
#print axioms A211384Rounding.tie_cube_add
#print axioms A211384Rounding.tie_cube_combine
