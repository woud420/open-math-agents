import A211384Track22FiniteCofaceReflectPool

/-!
# A small exceptional factor requires common greedy multipliers
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem reflect_common_value (hq : IsPrime q) (hr : IsPrime r) (hl : r<q) (hx : 0<x)
    (hn : x≤2^n) (he : a (r*x)=modulus (r*x)) (hy : a (r*x-1)^2<a (r*x)) :
    a (r*x-1)<cofaceFree q (r*x) x * (Nat.gcd (reflectPool q x) (reflectPool r x))^(n+1) := by
  have h₁ : a (r*x-1)<Q q x := by
    apply Nat.lt_of_mul_lt_mul_right (a:=a x)
    rw [quot]
    have hd := lt_index hr.large hx
    rw [Nat.pow_two] at hy
    exact lt_of_le_of_lt (Nat.mul_le_mul_left _ (term_mono (by omega : x≤r*x-1)))
      (lt_of_lt_of_le hy (term_mono (Nat.mul_le_mul_right x hl.le)))
  refine lt_of_lt_of_le h₁ ?_
  have hp := Nat.zero_lt_of_lt hq.large
  have hc := Nat.gcd_pos_of_pos_left (reflectPool r x) (reflect_pool_pos (x:=x) hp)
  have hd := Nat.le_of_dvd (Nat.pow_pos hc) (reflect_common hq hr hx hn he)
  rw [coface_free_eq hp hx]
  exact le_trans (le_of_eq (residual_mul (Q q x) (Q r x)).symm)
    (Nat.mul_le_mul_left _ hd)

end A211384Rounding
#print axioms A211384Rounding.reflect_common_value
