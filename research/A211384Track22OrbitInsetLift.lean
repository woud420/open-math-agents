import A211384Track22OrbitInsetStart

/-!
# Transfer a bound at a proper predecessor to all odd multiples
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem Prior.orbit_inset_lift (h : Prior n) (hx : 1 < x) (hw : 0 < w)
    (ho : ¬2 ∣ w) (hv : 0 < v) (hn : w*(w*(v*x)) < n)
    (hb : b*(a x*a x) < c*a (v*x)) :
    b*(a (w*x)*a (w*x)) < c*a (w*(w*(v*x))) := by
  have hu := Nat.le_mul_of_pos_left (w*(v*x)) hw
  have ht := h.row hw hv hx (.inl ho) (by omega)
  have hs := h.row hw (Nat.mul_pos hw hv) hx (.inl ho)
    (by rw [Nat.mul_assoc];exact hn)
  rw [Nat.mul_assoc] at hs
  have hg := Nat.mul_lt_mul_of_pos_left hb (Nat.mul_pos (q_pos hw (by omega))
    (q_pos hw (by omega)) : 0 < Q w x*Q w x)
  have hh := Nat.lt_of_lt_of_le hg (Nat.mul_le_mul_right (c*a (v*x)) (Nat.mul_le_mul hs ht))
  rw [Nat.mul_left_comm _ b, Nat.mul_left_comm _ c,
    Nat.mul_assoc (Q w (w*(v*x))), quot,quot, Nat.mul_assoc (Q w x),
    ← Nat.mul_assoc (Q w x) (a x),quot,Nat.mul_left_comm (Q w x),quot] at hh
  exact hh

theorem Prior.orbit_inset_extend (h : Prior n) (hx : 1 < x) (hw : 0 < w)
    (ho : ¬2 ∣ w) (hn : (w*x)*(w*x-1) < n)
    (hb : b*(a x*a x) < c*a (x*(x-1))) :
    b*(a (w*x)*a (w*x)) < c*a ((w*x)*(w*x-1)) := by
  have hv : w*(w*((x-1)*x)) ≤ (w*x)*(w*x-1) := by
    rw [Nat.mul_comm (x-1),Nat.mul_left_comm w x (x-1),← Nat.mul_assoc w x]
    apply Nat.mul_le_mul_left
    rw [Nat.mul_sub,Nat.mul_one]
    omega
  rw [Nat.mul_comm x] at hb
  exact Nat.lt_of_lt_of_le
    (h.orbit_inset_lift hx hw ho (by omega : 0 < x-1) (by omega) hb)
    (Nat.mul_le_mul_left _ (term_mono hv))

end A211384Rounding
#print axioms A211384Rounding.Prior.orbit_inset_lift
#print axioms A211384Rounding.Prior.orbit_inset_extend
