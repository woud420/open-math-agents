import A211384Track22CofaceWalkLarge

/-!
# Growth on intervals of ratio p over p minus one for fixed odd p
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem Prior.slow_step (h : Prior n) (hw : 1<w) (hp : IsPrime p) (hp' : 3≤p)
    (hc : 0<c) (ht : c≤t) (he : p*c≤(p-1)*t)
    (hy : 2*(p-1)*(t*w)<y) (hn : p*y≤n) :
    Q p w*a (c*w)≤Q p y*a (t*w) := by
  have hu : 0<p-1 := by omega
  have hv := Nat.le_mul_of_pos_left w (show 0<t by omega)
  obtain ⟨v,hv',ho,hl,hu'⟩ := offset_odd_ceil (Nat.zero_lt_of_lt hy) (by omega : 0<t*w)
  have hi : (p-1)*(v*(t*w))<p*y := by
    have ha := Nat.mul_le_mul_left (p-1) hu'
    have hh : p*y=(p-1)*y+y := by
      rw [←Nat.succ_mul,show (p-1).succ=p by omega]
    rw [Nat.mul_add,Nat.mul_left_comm (p-1) 2,←Nat.mul_assoc 2] at ha
    omega
  have hj := Nat.mul_le_mul_right w he
  rw [Nat.mul_assoc,Nat.mul_assoc] at hj
  have hb := Nat.le_mul_of_pos_left ((p-1)*(t*w)) hv'
  rw [Nat.mul_left_comm v (p-1)] at hb
  have hs := h.scale hp hw hc (.inl (by omega)) (by omega)
  have hm := h.product hu hv' (by omega : 1<t*w) (.inr ho) (by omega)
  have ha := Nat.le_trans (Nat.mul_le_mul (term_mono hj) (term_mono hl))
    (Nat.le_trans hm (Nat.mul_le_mul_right _ (term_mono (Nat.le_of_lt hi))))
  rw [←quot p y,Nat.mul_right_comm (Q p y)] at ha
  apply Nat.le_trans (Nat.mul_le_mul_right _ hs)
  rw [quot]
  exact Nat.le_of_mul_le_mul_right ha (positive (by omega))

end A211384Rounding
#print axioms A211384Rounding.Prior.slow_step
