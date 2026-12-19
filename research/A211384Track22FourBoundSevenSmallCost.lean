import A211384Track22FourBoundSevenSmallInsert

/-!
# Bounding every earlier doubling quotient with a small deletion
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s l : Nat}

theorem Prior.fb_seven_small_cost (h : Prior n) (hx : 1<x) (hi : 1<i)
    (hw : 10000*x≤w) (hu : 10000*i≤w) (hy : 17*w≤y)
    (hz : 2*y+10≤z) (hgap : 2*z≤5*y ∨ 5*y+10≤2*z) (hn : 14*z<n)
    (ha : Q 2 x≤b) (hb : Q 2 w≤b) (hc : Q 2 (7*w)≤b)
    (hf : Q 2 y≤b) (hh : Q 2 (7*z)≤b)
    (hl : Q 7 z≤b^5*(Q 7 x*Q 7 y)) :
    Q 2 i≤b^11 := by
  have h₁ := h.fb_seven_small_second hx hi hw hu hy (by omega) ha hb hc hf
  have h₂ := h.fb_seven_small_insert (by omega) hz hgap hn hf hh
  have h₃ := Nat.mul_le_mul_left (Q 7 y) h₁
  rw [Nat.mul_left_comm _ (b^4)] at h₃
  have h₄ := Nat.le_trans h₃ (Nat.mul_le_mul_left _ (Nat.le_trans h₂ (Nat.mul_le_mul_left _ hl)))
  rw [←Nat.mul_assoc, Nat.mul_comm (Q 7 y),←Nat.mul_assoc (b^2), ←Nat.pow_add,
    ←Nat.mul_assoc (b^4),←Nat.pow_add,Nat.mul_comm (b^(4+(2+5)))] at h₄
  exact Nat.le_of_mul_le_mul_left h₄ (Nat.mul_pos (q_pos (by decide) (by omega))
    (q_pos (by decide) (by omega)))

theorem fb_seven_small_five (hz : 0<z) (hh : z^2≤b^4*t) (hm : t≤b*(z*(y*x))) :
    z≤b^5*(x*y) := by
  rw [Nat.pow_two] at hh
  rw [Nat.mul_comm z,Nat.mul_comm y x] at hm
  have := square_cancel hz hh hm
  rw [←Nat.pow_succ] at this
  exact this

end A211384Rounding
#print axioms A211384Rounding.Prior.fb_seven_small_cost
#print axioms A211384Rounding.fb_seven_small_five
