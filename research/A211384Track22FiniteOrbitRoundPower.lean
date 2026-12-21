import A211384Track22FiniteOrbitRoundStep

/-!
# Iterating the full base jump from an arbitrary positive multiple
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem Peak.orbit_round_power (h : Peak p q (w+1)) (hc : 0<c)
    (hp : 8*((c+i)*(c+i))≤p) (hq : 8*((c+i)*(c+i))≤q)
    (hw : 4*(c+i)≤w) :
    a (w+1)^i*a (c*w)≤a w^i*a ((c+i)*w) := by
  induction i with
  | zero => simp
  | succ i ih =>
    have hs := Nat.mul_le_mul_left 8 (Nat.mul_le_mul
      (show c+i≤c+i.succ by omega) (show c+i≤c+i.succ by omega))
    have ht := ih (le_trans hs hp) (le_trans hs hq) (by omega)
    have hh := h.orbit_round_step (by omega : 0<c+i) hp hq hw
    rw [Nat.pow_succ',Nat.pow_succ',Nat.mul_assoc,Nat.mul_assoc (a w)]
    apply le_trans (Nat.mul_le_mul_left _ ht)
    rw [Nat.mul_left_comm,Nat.mul_left_comm (a w)]
    exact Nat.mul_le_mul_left _ hh.le

theorem Peak.orbit_round_double (h : Peak p q (w+1)) (hi : 0< i)
    (hp : 32*i^2≤p) (hq : 32*i^2≤q) (hw : 8*i≤w) :
    a (w+1)^i≤a w^i*Q 2 (i*w) := by
  apply Nat.le_of_mul_le_mul_right _ (positive (Nat.mul_pos hi (by omega : 0<w)))
  rw [Nat.mul_assoc (a w^i),quot,←Nat.mul_assoc 2,Nat.two_mul]
  have he : 8*((i+i)*(i+i))=32*i^2 := by ring
  exact h.orbit_round_power hi (by rwa [he]) (by rwa [he]) (by omega)

end A211384Rounding
#print axioms A211384Rounding.Peak.orbit_round_power
#print axioms A211384Rounding.Peak.orbit_round_double
