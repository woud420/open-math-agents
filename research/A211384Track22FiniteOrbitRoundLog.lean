import A211384Track22FiniteOrbitRoundSquare

/-!
# A numerical bound on the jump exponent at any peak with two large sides
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem Peak.orbit_round_log (h : Peak p q z) (hz : 27≤z)
    (hp : 32*i^2≤p) (hq : 32*i^2≤q) (hw : 8*i≤z-1) (hi : 2≤ i) :
    a z^(i+1)<a (z-1)^(i+2*(z-1).log2+8) := by
  rw [Nat.add_assoc i,Nat.pow_add (a (z-1)) i]
  exact lt_of_lt_of_le (h.orbit_round_peak hz hp hq hw hi)
    (Nat.mul_le_mul_left _ (slow_triple (by omega) (by omega) (le_refl _)))

theorem orbit_round_log_size (hw : 256≤w) : 8*(2*w.log2+6)≤w := by
  have h₁ : 8≤w.log2 := (Nat.le_log2 (by omega)).mpr hw
  have h₂ := (Nat.le_log2 (by omega : w≠0)).mp (Nat.le_refl _)
  apply le_trans _ h₂
  generalize w.log2=j at *
  clear h₂ hw
  induction j,h₁ using Nat.le_induction with
  | base => decide
  | succ j hj ih =>
    rw [Nat.pow_succ]
    omega

theorem Peak.orbit_round_log_square (h : Peak p q z) (hz : 257≤z)
    (hp : 32*(2*(z-1).log2+6)^2≤p) (hq : 32*(2*(z-1).log2+6)^2≤q) :
    a z<a (z-1)^2 := by
  have ha := h.orbit_round_log (by omega) hp hq (orbit_round_log_size (by omega)) (by omega)
  rw [show 2*(z-1).log2+6+2*(z-1).log2+8=2*(2*(z-1).log2+6+1) by omega,Nat.pow_mul] at ha
  exact Nat.lt_of_not_ge fun hh=>Nat.not_le_of_lt ha (Nat.pow_le_pow_left hh _)

end A211384Rounding
#print axioms A211384Rounding.Peak.orbit_round_log
#print axioms A211384Rounding.orbit_round_log_size
#print axioms A211384Rounding.Peak.orbit_round_log_square
