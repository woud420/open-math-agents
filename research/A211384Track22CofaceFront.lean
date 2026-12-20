import A211384Track22CofaceBackPoint

/-!
# An exact bound at the predecessor from a middle odd divisor
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem Prior.tall_front (h : Prior n) (hp : IsPrime p) (hx : 1<x)
    (hn : p*(2*x)≤n) (ha : TallJump p (2*x))
    (hu : 0<u) (ho : ¬2∣u) (hl : u<p) (hh : p≤2*u) (hd : u∣p*x-1) :
    a (p*x-1)<7*K p (2*x) := by
  obtain ⟨d,hd⟩ := hd
  have hv := Nat.mul_le_mul_right x hh
  rw [Nat.mul_assoc,Nat.mul_left_comm] at hv
  have hw := Nat.mul_lt_mul_of_pos_right hl (by omega : 0<x)
  have ht := Nat.le_mul_of_pos_right u (by omega : 0<x)
  have hd' : d<2*x := Nat.lt_of_mul_lt_mul_left (by omega : u*d<u*(2*x))
  have hd'' : 1<d := by
    have hy := Nat.mul_le_mul_right x hl
    rw [Nat.succ_mul] at hy
    exact Nat.lt_of_mul_lt_mul_left (by omega : u*1<u*d)
  have hd₀ : x≤d := Nat.le_of_mul_le_mul_left (by omega : u*x≤u*d) hu
  rw [hd]
  apply h.tall_offset_small hp (by omega) hn ha hd'' hd' hu (by decide : 0<2) (.inl ho)
    (by omega)
  rw [Nat.mul_left_comm,Nat.mul_left_comm p]
  omega

theorem back_smooth (hx : 3≤x) (hm : 2≤multiplier x) : a x≤2*a (x-1) := by
  have hw := Nat.mul_le_mul_right (modulus x) hm
  rw [multiplier_eq (by omega : 0<x)] at hw
  have := step_le hx
  omega

end A211384Rounding
#print axioms A211384Rounding.Prior.tall_front
#print axioms A211384Rounding.back_smooth
