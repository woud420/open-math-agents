import A211384Track22CofaceSlowStep

/-!
# A whole block of growth intervals below a prescribed quotient
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem Prior.slow_block (h : Prior n) (hw : 1<w) (hp : IsPrime p) (hp' : 3≤p)
    (hd : 0<d) (hc : 0<c) (ht : c+i≤p)
    (hy : 2*(p-1)*((c+i)*d*w)<y) (hn : p*y≤n)
    (ha : Q p y*k<b*Q p w) :
    k^i*a (c*d*w)≤b^i*a ((c+i)*d*w) := by
  induction i with
  | zero => simp
  | succ i ih =>
    have hl := Nat.mul_le_mul_right w (Nat.mul_le_mul_right d
      (show c+i≤c+i.succ by omega))
    have hu := ih (by omega) (Nat.lt_of_le_of_lt (Nat.mul_le_mul_left _ hl) hy)
    have he : p*((c+i)*d)≤(p-1)*((c+i.succ)*d) := by
      have hv := Nat.mul_le_mul_right d (show c+i≤p-1 by omega)
      rw [show c+i.succ=c+i+1 by omega,Nat.succ_mul,Nat.mul_add (p-1),
        show p*((c+i)*d)=(p-1)*((c+i)*d)+(c+i)*d by
          rw [←Nat.succ_mul,show (p-1).succ=p by omega]]
      exact Nat.add_le_add_left hv _
    have hx := Nat.mul_pos (show 0<c+i by omega) hd
    have hh := h.slow_step hw hp hp' hx (Nat.mul_le_mul_right d (by omega)) he hy hn
    have hi := Nat.mul_lt_mul_of_pos_right ha (positive (Nat.mul_pos hx (by omega : 0<w)))
    rw [Nat.mul_assoc (Q p y) k,Nat.mul_assoc b (Q p w)] at hi
    have hf := Nat.lt_of_lt_of_le hi (Nat.mul_le_mul_left _ hh)
    rw [Nat.mul_left_comm b] at hf
    have hg := Nat.le_of_lt (Nat.lt_of_mul_lt_mul_left hf)
    rw [Nat.pow_succ,Nat.pow_succ,Nat.mul_right_comm, Nat.mul_right_comm _ b]
    exact Nat.le_trans (Nat.mul_le_mul_right k hu) (by
      rw [Nat.mul_assoc (b^i) _ k,Nat.mul_assoc (b^i) _ b,Nat.mul_comm _ k,Nat.mul_comm _ b]
      exact Nat.mul_le_mul_left _ hg)

end A211384Rounding
#print axioms A211384Rounding.Prior.slow_block
