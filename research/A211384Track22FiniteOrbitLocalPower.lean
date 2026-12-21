import A211384Track22FiniteOrbitLocalFit

/-!
# Charging cumulative growth to each of several later disjoint intervals
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem Peak.orbit_local_step (h : Peak p q z) (hc : 0<c)
    (hp : 8*((c+1)*(c+1))≤p) (hq : 8*((c+1)*(c+1))≤q)
    (hz : w<z) (hw : 4*(c+1)*(z-w)≤w) :
    a z*a (c*w)<a w*a ((c+1)*w) := by
  have h₀ := Nat.le_mul_of_pos_right (4*(c+1)) (by omega : 0<z-w)
  obtain ⟨u,v,hu,hv,ho,ha,hb,hl⟩ := orbit_local_fit hc hp hq hz hw
  have ht := Nat.le_mul_of_pos_left w (show 0<c+1 by omega)
  have ha := h.orbit_step (by omega) hu hv (.inl ho) ha hb hc (by omega) hl
  rw [Nat.mul_comm (Q ..)] at ha
  have hb := Nat.mul_lt_mul_of_pos_right ha (positive (by omega : 0<w))
  rwa [Nat.mul_assoc,quot,Nat.mul_comm _ (a w)] at hb

theorem Peak.orbit_local_power (h : Peak p q z) (hc : 0<c)
    (hp : 8*((c+i)*(c+i))≤p) (hq : 8*((c+i)*(c+i))≤q)
    (hz : w<z) (hw : 4*(c+i)*(z-w)≤w) :
    a z^i*a (c*w)≤a w^i*a ((c+i)*w) := by
  induction i with
  | zero => simp
  | succ i ih =>
    have hs := Nat.mul_le_mul_left 8 (Nat.mul_le_mul
      (show c+i≤c+i.succ by omega) (show c+i≤c+i.succ by omega))
    have hh := Nat.mul_le_mul_right (z-w) (show 4*(c+i)≤4*(c+i.succ) by omega)
    have ht := ih (le_trans hs hp) (le_trans hs hq) (le_trans hh hw)
    have hh := h.orbit_local_step (by omega : 0<c+i) hp hq hz hw
    rw [Nat.pow_succ',Nat.pow_succ',Nat.mul_assoc,Nat.mul_assoc (a w)]
    apply le_trans (Nat.mul_le_mul_left _ ht)
    rw [Nat.mul_left_comm,Nat.mul_left_comm (a w)]
    exact Nat.mul_le_mul_left _ hh.le

theorem Peak.orbit_local_double (h : Peak p q z) (hi : 0< i)
    (hp : 32*i^2≤p) (hq : 32*i^2≤q) (hz : w<z) (hw : 8*i*(z-w)≤w) :
    a z^i≤a w^i*Q 2 (i*w) := by
  have := Nat.le_mul_of_pos_right (8*i) (by omega : 0<z-w)
  apply Nat.le_of_mul_le_mul_right _ (positive (Nat.mul_pos hi (by omega : 0<w)))
  rw [Nat.mul_assoc (a w^i),quot,←Nat.mul_assoc 2,Nat.two_mul]
  have he : 8*((i+i)*(i+i))=32*i^2 := by ring
  exact h.orbit_local_power hi (by rwa [he]) (by rwa [he]) hz (by rw [show 4*(i+i)=8*i by omega];exact hw)

end A211384Rounding
#print axioms A211384Rounding.Peak.orbit_local_step
#print axioms A211384Rounding.Peak.orbit_local_power
#print axioms A211384Rounding.Peak.orbit_local_double
