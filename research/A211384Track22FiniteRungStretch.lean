import A211384Track22FiniteRungEvery

/-!
# The exact stretch needed to pay for k copies of a deletion
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

def rungStretch (r k : Nat) := if r=2 then 2^(k+1)-1 else r^k

theorem rung_stretch (hr : 1<r) (hk : 0<k) : 1<rungStretch r k := by
  unfold rungStretch
  split
  · have := Nat.pow_le_pow_right (by decide : 0<2) (by omega : 2≤k+1)
    omega
  exact Nat.one_lt_pow (by omega) hr

theorem Prior.rung_stretch_cost (h : Prior n) (hr : IsPrime r) (hi : 1< i)
    (hz : rungStretch r k*i < n) :
    Q r i^k≤Q (rungStretch r k) i := by
  have hp := hr.large
  apply Nat.le_of_mul_le_mul_right _ (positive (by omega : 0< i))
  rw [quot (rungStretch r k)]
  by_cases he : r=2
  · subst r
    have hh := h.repeat_odd hi (by decide : 0<1) (by decide) (m:=k) (by
      rw [show (1:Nat)+1=2 by decide,←Nat.mul_assoc,←Nat.pow_succ]
      unfold rungStretch
      rw [if_pos rfl,Nat.sub_mul,Nat.one_mul]
      rw [Nat.sub_add_cancel (Nat.le_mul_of_pos_left _ (Nat.pow_pos (by decide : 0<2)))]) hz
    rwa [Nat.one_mul] at hh
  unfold rungStretch at hz ⊢
  rw [if_neg he] at hz ⊢
  have hh := h.tie_lift_repeat (by omega : 0<r) (odd_prime_not_even hr (by omega)) hi
    (by decide : 0<1) (t:=k) (by rw [Nat.one_mul];exact hz)
  rwa [Nat.one_mul] at hh

end A211384Rounding
#print axioms A211384Rounding.rung_stretch
#print axioms A211384Rounding.Prior.rung_stretch_cost
