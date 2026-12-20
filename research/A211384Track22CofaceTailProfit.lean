import A211384Track22CofaceTailIntersect

/-!
# Comparing the lost product with the cost of any set of rows
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem cut_profit {M A B C D : Nat}
    (h : M*(A*B)<C*D) (hh : D≤M*B) : A<C := by
  apply Nat.lt_of_mul_lt_mul_right (a:=M*B)
  rw [Nat.mul_left_comm A]
  exact Nat.lt_of_lt_of_le h (Nat.mul_le_mul_left _ hh)

theorem cut_primary {B C U V T Y : Nat}
    (hh : Y<(2*B*T)^2) (hg : (2*B*(C*(U*V)))^2≤Y) : C*(U*V)<T := by
  apply Nat.lt_of_mul_lt_mul_left (a:=2*B)
  apply Nat.lt_of_not_ge
  intro he
  exact Nat.not_le_of_gt (Nat.lt_of_le_of_lt hg hh) (Nat.pow_le_pow_left he 2)

end A211384Rounding
#print axioms A211384Rounding.cut_profit
#print axioms A211384Rounding.cut_primary
