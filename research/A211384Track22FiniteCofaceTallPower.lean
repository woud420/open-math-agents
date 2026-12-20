import A211384Track22FiniteCofaceTallTrim
import A211384Track22CofaceBinaryIter

/-!
# The fraction not supplied by a single exceptional factor
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem Prior.tall_power (h : Prior n) (hp : IsPrime p) (hr : IsPrime r)
    (ho : 3≤r) (hne : p≠r) (hx : 1<x) (hn : p*(r*x)≤n)
    (ha : TallJump p (r*x)) (he : a (p*(r*x))=modulus (p*(r*x)))
    (hk : 2^(k+2)-2<r) :
    a (r*x-1)^k*G p r x^(k+1)*a x<(7*faceTrim p (r*x) x)^(k+1) := by
  have hh := h.tall_trim hp hr ho hne (by omega) hn ha he
  have hv := h.pair_binary_iter hx
    (Nat.le_trans (Nat.le_mul_of_pos_left _ (Nat.zero_lt_of_lt hp.large)) hn) hk hr.large
  have hl := Nat.pow_lt_pow_left hh (by omega : k+1≠0)
  rw [Nat.mul_pow,Nat.mul_pow (7*_)] at hl
  have hd := Nat.mul_lt_mul_of_pos_right hl (positive (by omega : 0<x))
  rw [Nat.mul_assoc ((7*_)^_)] at hd
  have ht := Nat.lt_of_lt_of_le hd (Nat.mul_le_mul_left _ hv)
  rw [Nat.pow_succ (n:=a _),Nat.mul_right_comm _ (a _),
    Nat.mul_right_comm _ (a (r*x-1)) (a x)] at ht
  exact Nat.lt_of_mul_lt_mul_right ht

end A211384Rounding
#print axioms A211384Rounding.Prior.tall_power
