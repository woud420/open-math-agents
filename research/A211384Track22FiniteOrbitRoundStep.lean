import A211384Track22FiniteOrbitRoundFit

/-!
# The base jump amplifies at every consecutive multiple without a rounding assumption
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem Peak.orbit_round_row (h : Peak p q (w+1)) (hc : 0<c)
    (hp : 8*((c+1)*(c+1))≤p) (hq : 8*((c+1)*(c+1))≤q)
    (hw : 4*(c+1)≤w)
    (hd : 1<d) (he : d≤w) : Q c d*a (w+1)<a ((c+1)*w) := by
  obtain ⟨u,v,hu,hv,ho,ha,hb,hl⟩ := orbit_round_fit hc hp hq hw
  have ht := Nat.le_mul_of_pos_left w (show 0<c+1 by omega)
  exact h.orbit_step (by omega) hu hv (.inl ho) ha hb hc hd
    (le_trans (Nat.mul_le_mul_left _ (by omega)) hl)

theorem Peak.orbit_round_step (h : Peak p q (w+1)) (hc : 0<c)
    (hp : 8*((c+1)*(c+1))≤p) (hq : 8*((c+1)*(c+1))≤q)
    (hw : 4*(c+1)≤w) :
    a (w+1)*a (c*w)<a w*a ((c+1)*w) := by
  have ha := h.orbit_round_row hc hp hq hw (by omega : 1<w) le_rfl
  rw [Nat.mul_comm (Q ..)] at ha
  have hb := Nat.mul_lt_mul_of_pos_right ha (positive (by omega : 0<w))
  rwa [Nat.mul_assoc,quot,Nat.mul_comm _ (a w)] at hb

end A211384Rounding
#print axioms A211384Rounding.Peak.orbit_round_row
#print axioms A211384Rounding.Peak.orbit_round_step
