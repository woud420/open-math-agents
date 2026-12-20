import A211384Track22CofaceSlowTransfer

/-!
# Iteration without weakening the quotient ratio
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem Prior.slow_weak (h : Prior n) (hw : 1<w) (hp : IsPrime p)
    (he : 2*(c+i)≤p) (hc : 0<c) (hy : 4*((c+i)*(c+i))*w≤y) (hn : p*y≤n) :
    Q p w^i*a (c*w)≤Q p y^i*a ((c+i)*w) := by
  induction i with
  | zero => simp
  | succ i ih =>
    have hu := Nat.mul_le_mul_right w (Nat.mul_le_mul_left 4 (Nat.mul_le_mul
      (show c+i≤c+i.succ by omega) (show c+i≤c+i.succ by omega)))
    have ha := ih (by omega) (Nat.le_trans hu hy)
    have hg := h.walk_step hw hp (c:=c+i) (by omega) (by omega) hy hn
    rw [Nat.pow_succ,Nat.pow_succ,Nat.mul_right_comm, Nat.mul_right_comm _ (Q p y)]
    exact Nat.le_trans (Nat.mul_le_mul_right (Q p w) ha) (by
      rw [Nat.mul_assoc,Nat.mul_assoc,Nat.mul_comm _ (Q p w),Nat.mul_comm _ (Q p y)]
      exact Nat.mul_le_mul_left _ hg)

end A211384Rounding
#print axioms A211384Rounding.Prior.slow_weak
