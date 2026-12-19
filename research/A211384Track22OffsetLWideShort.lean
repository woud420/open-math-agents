import A211384Track22OffsetLWideMiddle

/-!
# The extra low third gives a pair bound from 37 through 43
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}

theorem Prior.off_wide_short (h : Prior n) (hp : 37≤p) (hq : p≤43) (hy : 10000≤y)
    (hz : 2*y+100≤z) (ht : 6*(p*z)+100≤t) (hn : 2*(p*t)<n)
    (hf : Q 2 y≤b) (hg : Q 2 (p*y)≤b) (hh : Q 2 z≤b) (hi : Q 2 (p*z)≤b)
    (hu : Q 2 ((t-1)/3)≤b) (hj : Q 2 t≤b) (hk : Q 2 (p*t)≤b) :
    Q p y^2*Q p z≤b^17*Q p t := by
  have hpz := Nat.mul_le_mul_right z hp
  have hpt := Nat.mul_le_mul_right t hp
  have ha := h.off_wide_middle hp hq hy hz ht (by omega) hf hg hi hu hj
  have hb := h.off_thirty_last (by omega) (by omega) (by omega) (by omega) (by omega) hh hi hj
  have hc := h.off_thirty_pack (by omega) (by omega) hn hk
  have hd := Nat.mul_le_mul ha hb
  rw [Nat.mul_mul_mul_comm,←Nat.pow_add] at hd
  rw [Nat.pow_succ b 16,Nat.mul_assoc (b^16)]
  exact Nat.le_trans hd (Nat.mul_le_mul_left _ hc)

end A211384Rounding
#print axioms A211384Rounding.Prior.off_wide_short
