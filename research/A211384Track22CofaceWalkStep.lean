import A211384Track22CofaceWalkFit

/-!
# Forcing growth at consecutive multiples from an earlier quotient decrease
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem Prior.walk_step (h : Prior n) (hw : 1<w) (hp : IsPrime p)
    (he : 2*(c+1)≤p) (hc : 0<c) (hy : 4*((c+1)*(c+1))*w≤y) (hn : p*y≤n) :
    Q p w*a (c*w)≤Q p y*a ((c+1)*w) := by
  obtain ⟨u,v,hu,hv,ho,hl,ht,hi⟩ := coface_walk_fit he hc (by omega : 0<w) hy
  have hb := Nat.le_mul_of_pos_left (u*((c+1)*w)) hv
  rw [Nat.mul_left_comm v u] at hb
  have hs := h.scale hp hw hc (.inl (by omega)) (by omega)
  have hm := h.product hu hv (by
    have := Nat.le_mul_of_pos_left w (show 0<c+1 by omega)
    omega : 1<(c+1)*w) ho (by omega)
  have ha := Nat.le_trans (Nat.mul_le_mul (term_mono hl) (term_mono ht))
    (Nat.le_trans hm (Nat.mul_le_mul_right _ (term_mono (Nat.le_of_lt hi))))
  rw [←quot p y,Nat.mul_right_comm (Q p y)] at ha
  apply Nat.le_trans (Nat.mul_le_mul_right _ hs)
  rw [quot]
  have hj := Nat.mul_pos (Nat.mul_pos (by decide : 0<4)
    (Nat.mul_pos (by omega : 0<c+1) (by omega : 0<c+1))) (by omega : 0<w)
  exact Nat.le_of_mul_le_mul_right ha (positive (by omega))

theorem Prior.walk_ratio (h : Prior n) (hw : 1<w) (hp : IsPrime p)
    (he : 2*(c+1)≤p) (hc : 0<c) (hy : 4*((c+1)*(c+1))*w≤y) (hn : p*y≤n)
    (hd : Q p y*k<b*Q p w) :
    k*a (c*w)<b*a ((c+1)*w) := by
  have ha := Nat.mul_lt_mul_of_pos_right hd (positive (Nat.mul_pos hc (by omega : 0<w)))
  rw [Nat.mul_assoc,Nat.mul_assoc] at ha
  have ht := h.walk_step hw hp he hc hy hn
  have hi := Nat.lt_of_lt_of_le ha (Nat.mul_le_mul_left _ ht)
  rw [Nat.mul_left_comm b] at hi
  exact Nat.lt_of_mul_lt_mul_left hi

end A211384Rounding
#print axioms A211384Rounding.Prior.walk_step
#print axioms A211384Rounding.Prior.walk_ratio
