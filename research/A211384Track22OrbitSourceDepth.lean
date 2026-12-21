import A211384Track22OrbitFinalPart

/-!
# Dividing an exclusive exponent over its possible chain length
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

variable {e : Nat}

theorem orbit_source_depth (he : 0<e) (x : Nat) :
    ∃ m, (x.log2+2)*m<e ∧ e≤(m+1)*(x.log2+2) := by
  refine ⟨(e-1)/(x.log2+2),?_,?_⟩
  · exact Nat.lt_of_le_of_lt (Nat.mul_div_le _ _) (by omega)
  have hh := Nat.lt_mul_div_succ (e-1) (show 0<x.log2+2 by omega)
  rw [Nat.mul_comm (x.log2+2)] at hh
  omega

theorem orbit_source_limit (hu : 0<u) (_he : 0<e)
    (hx : x.log2≤z.log2) (hy : y<u^e) (hm : e≤(m+1)*(x.log2+2)) :
    y<(u^(m+1))^(z.log2+2) := by
  rw [←Nat.pow_mul]
  exact Nat.lt_of_lt_of_le hy (Nat.pow_le_pow_right hu (Nat.le_trans hm
    (Nat.mul_le_mul_left _ (by omega))))

end A211384Rounding
#print axioms A211384Rounding.orbit_source_depth
#print axioms A211384Rounding.orbit_source_limit
