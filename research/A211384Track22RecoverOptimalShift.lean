import A211384Track22RecoverOptimal

/-!
# Transferring a unit step or a short interval across the maximizing pair
-/

namespace A211384Rounding.LastFall

variable {n p q z x y i j u v t b d c k l r s w : ℕ}

open PowerLoss

theorem shift_jump (hu : x ≤ u) (hv : v ≤ y)
    (ha : a u*a v ≤ a x*a y) :
    (a u-a x)*a v ≤ a x*(a y-a v) := by
  have hh := Nat.mul_le_mul_right (a v) (term_mono hu)
  have hi := Nat.mul_le_mul_left (a x) (term_mono hv)
  rw [Nat.sub_mul,Nat.mul_sub];omega

theorem shift_unit (hx : 1 < x) (hy : x+1 ≤ y)
    (ha : a (x+1)*a (y-1) ≤ a x*a y) (he : a y=a (y-1)+1) :
    y=x+1 ∧ a (x+1)=a x+1 := by
  have hh := shift_jump (by omega : x ≤ x+1) (by omega : y-1 ≤ y) ha
  rw [he,Nat.add_sub_cancel_left,Nat.mul_one] at hh
  have hi := increases x
  have hl := (Nat.le_mul_of_pos_left (a (y-1))
    (by omega : 0 < a (x+1)-a x)).trans hh
  have ht := gap (show x ≤ y-1 by omega)
  have hx' := positive (by omega : 0 < x)
  have hm := Nat.le_of_mul_le_mul_right (hh.trans (by
    rw [Nat.one_mul];omega : a x ≤ 1*a (y-1))) (by omega)
  omega

theorem BestTie.shift (h : BestTie n z x y)
    (hy : 3*z < y) (ht : x*y+y < (n+1)*z+x+1) :
    (a (x+1)-a x)*a (y-1) ≤ a x*(a y-a (y-1)) ∧
    (x < y → a y=a (y-1)+1 → y=x+1) := by
  have hz := h.after_two
  have hx := h.left
  have h₀ := h.fit
  have ha := h.best (x+1) (y-1) (by omega) (by omega) (by
    rw [Nat.mul_sub,Nat.add_mul,Nat.one_mul,Nat.mul_one];omega)
  exact ⟨shift_jump (by omega) (by omega) ha,
    fun hl he => (shift_unit (by omega) (by omega) ha he).1⟩

end A211384Rounding.LastFall

#print axioms A211384Rounding.LastFall.shift_jump
#print axioms A211384Rounding.LastFall.shift_unit
#print axioms A211384Rounding.LastFall.BestTie.shift
