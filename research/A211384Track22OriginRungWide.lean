import A211384Track22OriginRungProduct

/-!
# Combining the cubic lower bound with prime deletion costs
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem rung_wide {Y U C R : Nat} (hu : Y^3<C*U) (hm : C≤R^2) (hk : 0<k) :
    Y^(3*k)<U^k*R^(2*k) := by
  rw [Nat.pow_mul,Nat.pow_mul,←Nat.mul_pow,Nat.mul_comm U]
  exact Nat.pow_lt_pow_left (Nat.lt_of_lt_of_le hu (Nat.mul_le_mul_right _ hm)) (by omega)

theorem rung_wide_split {Y U C R B T : Nat} (hu : Y^3<C*U)
    (hm : C≤R) (ht : U≤B*T) (hb : B*R≤Y^2) :
    Y<T := by
  apply Nat.lt_of_mul_lt_mul_left (a:=Y^2)
  rw [←Nat.pow_succ]
  apply Nat.lt_of_lt_of_le hu
  have hv := Nat.mul_le_mul hm ht
  rw [←Nat.mul_assoc,Nat.mul_comm R] at hv
  exact Nat.le_trans hv (Nat.mul_le_mul_right _ hb)

theorem rung_wide_split_two {Y U C R B T : Nat} (hu : Y^3<C*U)
    (hm : C≤R) (ht : U≤B*T) (hb : B≤Y) (hk : 0<k) :
    Y^(2*k)<T^k*R^k := by
  have hv := Nat.mul_le_mul hm ht
  rw [Nat.mul_left_comm,Nat.mul_comm R] at hv
  have hh := Nat.lt_of_lt_of_le hu (Nat.le_trans hv (Nat.mul_le_mul_right _ hb))
  rw [Nat.pow_succ'] at hh
  rw [Nat.pow_mul,←Nat.mul_pow]
  exact Nat.pow_lt_pow_left (Nat.lt_of_mul_lt_mul_left hh) (by omega)

end A211384Rounding
#print axioms A211384Rounding.rung_wide
#print axioms A211384Rounding.rung_wide_split
#print axioms A211384Rounding.rung_wide_split_two
