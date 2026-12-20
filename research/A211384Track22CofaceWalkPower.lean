import A211384Track22CofaceWalkStep

/-!
# Iterating the decrease across disjoint intervals
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem Prior.walk_power (h : Prior n) (hw : 1<w) (hp : IsPrime p)
    (he : 2*(c+i)≤p) (hc : 0<c) (hy : 4*((c+i)*(c+i))*w≤y) (hn : p*y≤n)
    (hd : Q p y*k<b*Q p w) :
    k^i*a (c*w)≤b^i*a ((c+i)*w) := by
  induction i with
  | zero => rw [Nat.pow_zero,Nat.pow_zero,Nat.add_zero];exact Nat.le_refl _
  | succ i ih =>
    have hu := Nat.mul_le_mul_right w (Nat.mul_le_mul_left 4 (Nat.mul_le_mul
      (show c+i≤c+i.succ by omega) (show c+i≤c+i.succ by omega)))
    have ha := ih (by omega) (Nat.le_trans hu hy)
    have hb := h.walk_ratio hw hp (c:=c+i) (by omega) (by omega) hy hn hd
    rw [Nat.pow_succ,Nat.pow_succ,Nat.mul_right_comm, Nat.mul_right_comm _ b]
    exact Nat.le_trans (Nat.mul_le_mul_right k ha) (by
      rw [Nat.mul_assoc,Nat.mul_assoc,Nat.mul_comm _ k,Nat.mul_comm _ b]
      exact Nat.mul_le_mul_left _ (Nat.le_of_lt hb))

theorem Prior.walk_power_lt (h : Prior n) (hw : 1<w) (hp : IsPrime p)
    (he : 2*(c+i+1)≤p) (hc : 0<c) (hy : 4*((c+i+1)*(c+i+1))*w≤y) (hn : p*y≤n)
    (hd : Q p y*k<b*Q p w) :
    k^(i+1)*a (c*w)<b^(i+1)*a ((c+i+1)*w) := by
  have hu := Nat.mul_le_mul_right w (Nat.mul_le_mul_left 4 (Nat.mul_le_mul
    (show c+i≤c+i+1 by omega) (show c+i≤c+i+1 by omega)))
  have ha := h.walk_power hw hp (by omega : 2*(c+i)≤p) hc (Nat.le_trans hu hy) hn hd
  have hb := h.walk_ratio hw hp he (by omega) hy hn hd
  have hb' := Nat.pos_of_mul_pos_right (Nat.zero_lt_of_lt hd)
  rw [Nat.pow_succ,Nat.pow_succ,Nat.mul_right_comm, Nat.mul_right_comm _ b]
  exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_right k ha) (by
    rw [Nat.mul_assoc,Nat.mul_assoc,Nat.mul_comm _ k,Nat.mul_comm _ b]
    exact Nat.mul_lt_mul_of_pos_left hb (Nat.pow_pos hb'))

end A211384Rounding
#print axioms A211384Rounding.Prior.walk_power
#print axioms A211384Rounding.Prior.walk_power_lt
