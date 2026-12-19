import A211384Track22OffsetLNineMiddle

/-!
# Pair transfer at nineteen using the additional third
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}

theorem Prior.off_nine_near (h : Prior n) (hy : 10000≤y) (hz : 2*y+100≤z)
    (ht : 114*z≤t) (hn : 38*t<n)
    (hf : Q 2 y≤b) (hg : Q 2 z≤b)
    (hi : Q 2 (19*z)≤b) (hu : Q 2 ((t-1)/3)≤b) (hj : Q 2 t≤b) (hk : Q 2 (19*t)≤b) :
    Q 19 y^2*Q 19 z≤b^13*Q 19 t := by
  have ha := h.off_nine_middle hy hz ht (by omega) hf hi hu hj
  have hb := h.off_nine_last (by omega) ht (by omega) hg hi hj
  have hc := h.off_nine_pack (by omega) hn hk
  have hd := Nat.mul_le_mul hb (Nat.pow_le_pow_left ha 2)
  rw [Nat.mul_pow,←Nat.pow_mul,Nat.mul_mul_mul_comm,←Nat.pow_add,Nat.pow_two (Q 3 _)] at hd
  rw [Nat.pow_succ b 12,Nat.mul_assoc (b^12),Nat.mul_comm _ (Q 19 z)]
  exact Nat.le_trans hd (Nat.mul_le_mul_left _ hc)

end A211384Rounding
#print axioms A211384Rounding.Prior.off_nine_near
