import A211384Track22TriEnd

/-!
# Repeatedly moving a quotient of odd order to higher multiples
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}

theorem Prior.tri_repeat (h : Prior n) (hu : 0<u) (ho : ¬2∣u)
    (hz : 1<z) (hi : 0<i) (hn : u^m*(i*z)<n) :
    Q u z^m*a (i*z)≤a (u^m*(i*z)) := by
  induction m generalizing i with
  | zero => rw [Nat.pow_zero,Nat.pow_zero,Nat.one_mul,Nat.one_mul];exact Nat.le_refl _
  | succ m ih =>
    rw [Nat.pow_succ (n:=u),Nat.mul_assoc (u^m)] at hn ⊢
    have hh := Nat.le_mul_of_pos_left (u*(i*z)) (Nat.pow_pos hu (n:=m))
    have hi' := h.row hu hi hz (.inl ho) (Nat.lt_of_le_of_lt hh hn)
    have hc := Nat.mul_le_mul_right (a (i*z)) hi'
    rw [quot] at hc
    rw [←Nat.mul_assoc u i] at hn ⊢ hc
    rw [Nat.pow_succ,Nat.mul_assoc (Q u z^m)]
    exact Nat.le_trans (Nat.mul_le_mul_left _ hc) (ih (Nat.mul_pos hu hi) hn)

theorem Prior.tri_shift (h : Prior n) (hu : 0<u) (ho : ¬2∣u)
    (hz : 1<z) (hx : 0<x) (hl : u^m*(x+z)≤y) (hn : y<n) :
    Q u z^m*a x≤a y := by
  obtain ⟨i,hi,ha,hb⟩ := ceil_mul (by omega : 0<z) hx
  have ht := Nat.le_trans (Nat.mul_le_mul_left (u^m) (Nat.le_of_lt hb)) hl
  exact Nat.le_trans (Nat.mul_le_mul_left _ (term_mono ha)) (Nat.le_trans
    (h.tri_repeat hu ho hz hi (Nat.lt_of_le_of_lt ht hn)) (term_mono ht))

theorem Prior.tri_move (h : Prior n) (hu : 0<u) (ho : ¬2∣u)
    (hz : 1<z) (hx : 0<x) (hl : u*(x+z)≤y) (hn : y<n) :
    Q u z*a x≤a y := by
  have hi := h.tri_shift hu ho hz hx (m:=1) (by rw [Nat.pow_one];exact hl) hn
  rw [Nat.pow_one] at hi
  exact hi

end A211384Rounding
#print axioms A211384Rounding.Prior.tri_repeat
#print axioms A211384Rounding.Prior.tri_shift
#print axioms A211384Rounding.Prior.tri_move
