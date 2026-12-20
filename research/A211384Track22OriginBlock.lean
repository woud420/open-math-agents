import A211384Track22OriginForce

/-!
# Transferring a large fall to every index of the final interval
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem Crossing.interval_prior (h : Crossing p q z) (hl : q*(z-1)≤i) :
    Q p (z-1)*a (q*(z-1))≤Q p i*a i :=
  Nat.le_trans (Nat.mul_le_mul_right _ h.previous)
    (by rw [quot,quot];exact term_mono (Nat.mul_le_mul_left p hl))

theorem ShortInterior.block (hs : ShortInterior p q z) (h : Crossing p q z)
    (hl : q*(z-1)≤i) (hr : i<q*z) :
    Q p (z-1)*a (z-1)<Q p i*(a (z-1)+7) := by
  have hz := h.hz
  have hp := h.hp
  have hi : a i<Q q (z-1)*(a (z-1)+7) := by
    apply Nat.lt_of_le_of_lt (term_mono (by omega : i≤q*z-1))
    rw [interval_decompose h.hq (by omega),Nat.mul_add,Nat.mul_comm _ 7]
    exact Nat.add_lt_add_left hs.symm.left _
  have hh := Nat.lt_of_le_of_lt (h.interval_prior hl)
    (Nat.mul_lt_mul_of_pos_left hi (q_pos (by omega) (Nat.lt_of_lt_of_le (Nat.mul_pos (by have := h.hq;omega) (by omega)) hl)))
  rw [←quot q (z-1),Nat.mul_left_comm (Q p (z-1)),Nat.mul_left_comm (Q p i)] at hh
  exact Nat.lt_of_mul_lt_mul_left hh

def BlockFall (p q z : Nat) :=
  ∀ i, q*(z-1)≤i → i<q*z → Q p z*a (z-1)<7*Q p i

theorem ShortInterior.fall (hs : ShortInterior p q z) (h : Crossing p q z)
    (hy : 42≤a (z-1)) (hd : Q p z*a (z-1)<6*Q p (z-1)) : BlockFall p q z := by
  intro i hl hr
  apply Nat.lt_of_mul_lt_mul_right (a:=a (z-1))
  have hv := Nat.mul_lt_mul_of_pos_left (hs.block h hl hr) (by decide : 0<6)
  rw [←Nat.mul_assoc, Nat.mul_left_comm 6 (Q p i)] at hv
  rw [Nat.mul_comm 7 (Q p i),Nat.mul_assoc (Q p i)]
  exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.le_of_lt hd))
    (Nat.lt_of_lt_of_le hv (Nat.mul_le_mul_left _ (by omega)))

end A211384Rounding
#print axioms A211384Rounding.Crossing.interval_prior
#print axioms A211384Rounding.ShortInterior.block
#print axioms A211384Rounding.ShortInterior.fall
