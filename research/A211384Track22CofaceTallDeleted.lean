import A211384Track22CofaceTallWindow

/-!
# Every eligible earlier term is small compared with the full pitch
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem Prior.tall_deleted (h : Prior n) (hp : IsPrime p) (hr : IsPrime r)
    (ho : 3≤r) (hne : p≠r) (hx : 0<x) (hn : p*(r*x)≤n)
    (ha : TallJump p (r*x)) :
    a (p*x)<7*K p (r*x) := by
  have he := h.pair_tall hp hr ho hne hx hn ha
  have hl := Nat.mul_le_mul_right x ho
  rw [Nat.mul_comm (a (r*x-1))] at he
  exact Nat.lt_of_mul_lt_mul_right (Nat.lt_of_lt_of_le he
    (Nat.mul_le_mul_left _ (term_mono (by omega : 2*x≤r*x-1))))

theorem Prior.tall_divisor (h : Prior n) (hp : IsPrime p)
    (hz : 0<z) (hn : p*z≤n) (ha : TallJump p z) (hd : x∣z)
    (hr : IsPrime r) (ho : 3≤r) (hne : p≠r) (hi : r∣z/x) :
    a (p*x)<7*K p z := by
  obtain ⟨y,hy⟩ := hi
  have he := Nat.div_mul_cancel hd
  rw [hy,Nat.mul_assoc] at he
  subst z
  have ht := Nat.pos_of_mul_pos_left hz
  have hy' := Nat.pos_of_mul_pos_right ht
  exact Nat.lt_of_le_of_lt (term_mono (Nat.mul_le_mul_left p (Nat.le_mul_of_pos_left x hy')))
    (h.tall_deleted hp hr ho hne ht hn ha)

end A211384Rounding
#print axioms A211384Rounding.Prior.tall_deleted
#print axioms A211384Rounding.Prior.tall_divisor
