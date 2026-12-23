import A211384Track22RecoverRimBase

/-!
# Every early doubling quotient agrees when both excesses are small
-/

namespace A211384Rounding.LastFall

variable {n p q z x y i j u v t b d c k l r s w : ℕ}

theorem FirstTilt.lock_two (h : FirstTilt n z x y) (hx : 2*z < x)
    (hu : a x-a (2*z) ≤ a z) (hv : a y-a (3*z) ≤ a z)
    (hl : 3*z ≤ t) (hr : t ≤ y) : Q 2 t = Q 2 z := by
  have hz := h.base
  have hn : 2*y < n := by
    apply Nat.lt_of_mul_lt_mul_right (a:=z)
    have hh := (Nat.mul_le_mul_right y (show 2*z+1 ≤ x by omega)).trans_lt h.fit
    rw [Nat.add_mul,Nat.one_mul,Nat.mul_right_comm,Nat.add_mul,Nat.one_mul] at hh
    have := h.right
    omega
  have hh := h.binary_pre hz hl (by omega)
  apply le_antisymm _ hh
  by_cases he : t=y
  · exact he ▸ (h.flat_two hx hu).le
  have ht := PowerLoss.strict_index
    (show 2*t < 2*y by omega)
  rw [←quot 2 t,←quot 2 y,h.flat_two hx hu] at ht
  have hv' := term_mono hl
  have hs := (term_mono (by omega : 2*z ≤ 3*z)).trans hv'
  have hm := ht.trans_le (Nat.mul_le_mul_left _ (by omega : a y ≤ a t+a z))
  rw [Nat.mul_add,quot 2 z] at hm
  by_contra! hk
  have := Nat.mul_le_mul_right (a t) (show Q 2 z+1 ≤ Q 2 t by omega)
  rw [Nat.add_mul,Nat.one_mul] at this
  omega

theorem FirstTilt.lock_jump (h : FirstTilt n z x y) (hx : 2*z < x)
    (hu : a x-a (2*z) ≤ a z) (hv : a y-a (3*z) ≤ a z)
    (hl : 3*z < t) (hr : t ≤ y) :
    a (2*t)-a (2*(t-1)) = Q 2 z*(a t-a (t-1)) := by
  rw [←quot 2 t,←quot 2 (t-1),h.lock_two hx hu hv hl.le hr,
    h.lock_two hx hu hv (by omega : 3*z ≤ t-1) (by omega),Nat.mul_sub]

end A211384Rounding.LastFall

#print axioms A211384Rounding.LastFall.FirstTilt.lock_two
#print axioms A211384Rounding.LastFall.FirstTilt.lock_jump
