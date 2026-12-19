import A211384Track22FourBoundScaledInsert

/-!
# Bounding every earlier doubling quotient with a small deletion
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s l : Nat}

theorem Prior.fb_small_cost (h : Prior n) (hx : 1<x) (hi : 1<i)
    (hw : 10000*x≤w) (hu : 10000*i≤w) (hy : 29*w≤y)
    (hy' : y≤31*w ∨ 33*w≤y) (hz : 2*y+10≤z) (hn : 26*z<n)
    (ha : Q 2 x≤b) (hb : Q 2 w≤b) (hc : Q 2 (13*w)≤b)
    (hf : Q 2 y≤b) (hg : Q 2 z≤b) (hh : Q 2 (13*z)≤b)
    (hl : Q 13 z≤b^6*(Q 13 x*Q 13 y)) :
    Q 2 i≤b^13 := by
  have h₁ := h.fb_small_second hx hi hw hu hy hy' hz hn ha hb hc hf hg
  have h₂ := h.fb_small_insert (by omega) hz hn hf hh
  have h₃ := Nat.mul_le_mul_left (Q 13 y) h₁
  rw [Nat.mul_left_comm _ (b^5)] at h₃
  have h₄ := Nat.le_trans h₃ (Nat.mul_le_mul_left _ (Nat.le_trans h₂ (Nat.mul_le_mul_left _ hl)))
  rw [←Nat.mul_assoc, Nat.mul_comm (Q 13 y),←Nat.mul_assoc (b^2), ←Nat.pow_add,
    ←Nat.mul_assoc (b^5),←Nat.pow_add,Nat.mul_comm (b^(5+(2+6)))] at h₄
  exact Nat.le_of_mul_le_mul_left h₄ (Nat.mul_pos (q_pos (by decide) (by omega))
    (q_pos (by decide) (by omega)))

theorem fb_small_six (hz : 0<z) (hh : z^2≤b^5*t) (hm : t≤b*(z*(y*x))) :
    z≤b^6*(x*y) := by
  rw [Nat.pow_two] at hh
  rw [Nat.mul_comm z,Nat.mul_comm y x] at hm
  have := square_cancel hz hh hm
  rw [←Nat.pow_succ] at this
  exact this

end A211384Rounding
#print axioms A211384Rounding.Prior.fb_small_cost
#print axioms A211384Rounding.fb_small_six
