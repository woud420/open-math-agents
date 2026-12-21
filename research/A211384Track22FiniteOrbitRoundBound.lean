import A211384Track22FiniteOrbitRoundTop

/-!
# Bounding every base jump at a peak by the prime count in one window
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem Peak.orbit_round_peak (h : Peak p q z) (hz : 27≤z)
    (hp : 32*i^2≤p) (hq : 32*i^2≤q) (hw : 8*i≤z-1) (hi : 2≤ i) :
    a z^(i+1)<a (z-1)^i*a (3*(z-1)) := by
  obtain ⟨w,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : z≠0)
  rw [show w.succ-1=w by omega]
  exact h.orbit_round_top hi hp hq (by omega) (by omega)

theorem Peak.orbit_round_bound (h : Peak p q z) (hz : 27≤z)
    (hp : 32*i^2≤p) (hq : 32*i^2≤q) (hw : 8*i≤z-1) (hi : 2≤ i)
    (he : OrbitCount (z-1) k) :
    a z^(i+1)<a (z-1)^(i+2*k+8) := by
  rw [Nat.add_assoc i,Nat.pow_add (a (z-1)) i]
  exact lt_of_lt_of_le (h.orbit_round_peak hz hp hq hw hi)
    (Nat.mul_le_mul_left _ (orbit_three_bound (by omega) he))

theorem Peak.orbit_round_record (h : Peak p q z) (hz : 27≤z)
    (hp : 32*i^2≤p) (hq : 32*i^2≤q) (hw : 8*i≤z-1) (hi : 2≤ i)
    (ht : a (z-1)^(i+2*k+8)≤a z^(i+1)) : OrbitRecord (z-1) k := by
  rw [Nat.add_assoc i,Nat.pow_add (a (z-1)) i] at ht
  exact A211384Rounding.orbit_gain_record (by omega) (Nat.lt_of_mul_lt_mul_left
    (lt_of_le_of_lt ht (h.orbit_round_peak hz hp hq hw hi)))

end A211384Rounding
#print axioms A211384Rounding.Peak.orbit_round_peak
#print axioms A211384Rounding.Peak.orbit_round_bound
#print axioms A211384Rounding.Peak.orbit_round_record
