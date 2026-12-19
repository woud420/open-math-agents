import A211384Track22JointFixedRoute

/-!
# The square transfer across the full range at twenty-three
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}

theorem Prior.fixed_pair_23 (h : Prior n) (hy : 10000≤y)
    (hz : 6*y+100≤z) (hu : 2*z+100≤23*y) (ht : 46*z+100≤t) (hn : 2*t<n)
    (hh : Q 2 (23*y)≤b) (hi : Q 2 (23*z)≤b) (hj : Q 2 t≤b) :
    Q 3 ((z+2)/3)^2≤b^3*Q 3 ((t+2)/3) := by
  let v := (z+2)/3
  have hv : z≤3*v ∧ 3*v≤z+2 := by unfold v;omega
  have he {i k : Nat} := h.fixed_pair_route (i:=i) (k:=k) (by omega : 1<v) (by omega : 10000≤23*z)
    (by omega : 2*(23*z)+100≤t) hn hi hj hh
  by_cases h₁ : 23*y≤8*v
  · exact he (by decide : 0<4) (by decide : 0<5) (by decide)
      (by omega) (by omega) (by omega) (by omega) (by omega)
  by_cases h₂ : 23*y≤10*v
  · exact he (by decide : 0<5) (by decide : 0<3) (by decide)
      (by omega) (by omega) (by omega) (by omega) (by omega)
  exact he (by decide : 0<6) (by decide : 0<3) (by decide)
    (by omega) (by omega) (by omega) (by omega) (by omega)

end A211384Rounding
#print axioms A211384Rounding.Prior.fixed_pair_23
