import A211384Track22OrbitFixed

/-!
# Comparing an earlier longer quotient with a later shorter quotient
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem Prior.orbit_skew (h : Prior n) (hw : 1<w) (hp : 1<p)
    (hs : 0<s) (ho : ¬2∣s ∨ ¬2∣c) (hc : 0<c) (ht : 0<t)
    (he : s*c≤(p-1)*t) (hy : 2*(p-1)*(t*w)≤y)
    (hy' : 0<y) (hn : p*y≤n) :
    Q s w*a (c*w)≤Q p y*a (t*w) := by
  have hv := Nat.le_mul_of_pos_left w ht
  obtain ⟨v,hv',hv₀,hl,hu'⟩ := odd_above (by omega : 0<t*w) hy'
  have hi : (p-1)*(v*(t*w))<p*y := by
    have ha := Nat.mul_lt_mul_of_pos_left hu' (show 0<p-1 by omega)
    have hh : p*y=(p-1)*y+y := by
      rw [←Nat.succ_mul,show (p-1).succ=p by omega]
    rw [Nat.mul_add,Nat.mul_left_comm (p-1) 2,←Nat.mul_assoc 2] at ha
    omega
  have hj := Nat.mul_le_mul_right w he
  rw [Nat.mul_assoc,Nat.mul_assoc] at hj
  have hb := Nat.le_mul_of_pos_left ((p-1)*(t*w)) hv'
  rw [Nat.mul_left_comm v (p-1)] at hb
  have h₁ := h.row hs hc hw ho (by omega)
  have h₂ := h.product (by omega : 0<p-1) hv' (by omega : 1<t*w) (.inr hv₀) (by omega)
  have ha := Nat.le_trans (Nat.mul_le_mul (term_mono hj) (term_mono hl))
    (Nat.le_trans h₂ (Nat.mul_le_mul_right _ (term_mono (Nat.le_of_lt hi))))
  rw [←quot p y,Nat.mul_right_comm (Q p y)] at ha
  apply Nat.le_trans (Nat.mul_le_mul_right _ h₁)
  rw [quot]
  exact Nat.le_of_mul_le_mul_right ha (positive hy')

end A211384Rounding
#print axioms A211384Rounding.Prior.orbit_skew
