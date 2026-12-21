import A211384Track22FiniteOrbitShareHalf

/-!
# A weighted bound distinguishing late even moduli and excluding square-sized jumps
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem Prior.orbit_weighted_three (h : Prior n) (hw : 1<w) (hn : w<n)
    (hc : OrbitCover w t k) (hb : OrbitEven w t b) (ht : 0<t) :
    a (3*w)^t≤a w^(k+b+5*t) := by
  rw [show k+b+5*t=k+b+3*t+2*t by omega]
  exact orbit_power_sum hw ht (by omega) (by omega)
    (fun _ hd he=>h.orbit_late hw hn hc hb ht hd he) (by omega)

theorem Peak.orbit_weighted_jump (h : Peak p q z) (hz : 27≤z)
    (hp : 32*i^2≤p) (hq : 32*i^2≤q) (hw : 8*i≤z-1) (hi : 2≤ i)
    (hc : OrbitCover (z-1) t k) (hb : OrbitEven (z-1) t b) (ht : 0<t) :
    a z^((i+1)*t)<a (z-1)^(i*t+k+b+5*t) := by
  have hl := h.pair.left.large
  have hr := h.pair.right.large
  have hn := Nat.le_mul_of_pos_left z (Nat.mul_pos (by omega : 0<p) (by omega : 0<q))
  have ha := h.before.orbit_weighted_three (by omega) (by omega) hc hb ht
  have hh := Nat.pow_lt_pow_left (h.orbit_round_peak hz hp hq hw hi) (by omega : t≠0)
  rw [Nat.mul_pow,←Nat.pow_mul,←Nat.pow_mul] at hh
  rw [show i*t+k+b+5*t=i*t+(k+b+5*t) by omega,Nat.pow_add (a _) (i*t)]
  exact lt_of_lt_of_le hh (Nat.mul_le_mul_left _ ha)

theorem Peak.orbit_weighted_square (h : Peak p q z) (hz : 27≤z)
    (hp : 32*i^2≤p) (hq : 32*i^2≤q) (hw : 8*i≤z-1) (hi : 2≤ i)
    (hc : OrbitCover (z-1) t k) (hb : OrbitEven (z-1) t b) (ht : 0<t)
    (hl : k+b+3*t≤ i*t) : a z<a (z-1)^2 := by
  have ha := h.orbit_weighted_jump hz hp hq hw hi hc hb ht
  by_contra! hu
  have hy := positive (by omega : 0<z-1)
  apply not_lt_of_ge _ ha
  apply le_trans _ (Nat.pow_le_pow_left hu _)
  rw [←Nat.pow_mul]
  exact Nat.pow_le_pow_right hy (by rw [Nat.add_mul,Nat.one_mul];omega)

end A211384Rounding
#print axioms A211384Rounding.Prior.orbit_weighted_three
#print axioms A211384Rounding.Peak.orbit_weighted_jump
#print axioms A211384Rounding.Peak.orbit_weighted_square
