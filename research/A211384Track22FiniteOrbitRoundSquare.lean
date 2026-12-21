import A211384Track22FiniteOrbitRoundBound

/-!
# A direct exclusion for square-sized base jumps at peaks with large sides
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem Peak.orbit_round_square (h : Peak p q z) (hz : 27≤z)
    (hp : 32*(2*k+6)^2≤p) (hq : 32*(2*k+6)^2≤q)
    (hw : 8*(2*k+6)≤z-1) (he : OrbitCount (z-1) k) :
    a z<a (z-1)^2 := by
  have ha := h.orbit_round_bound hz hp hq hw (by omega) he
  rw [show 2*k+6+2*k+8=2*(2*k+6+1) by omega,Nat.pow_mul] at ha
  exact Nat.lt_of_not_ge fun hh=>Nat.not_le_of_lt ha (Nat.pow_le_pow_left hh _)

theorem Peak.orbit_round_descent (h : Peak p q z) (hz : 27≤z)
    (hc : ¬Nat.Prime z)
    (hs : (test p q z).oneSided (a (z-1)+2))
    (hh : a (z-1)<2*(slots p q z+1))
    (hp : 32*(2*k+6)^2≤p) (hq : 32*(2*k+6)^2≤q)
    (hw : 8*(2*k+6)≤z-1) (he : OrbitCount (z-1) k) :
    FailedComposite p q z ∧ Earlier (p*q*z) := by
  apply h.test_descent (by omega) hc
  intro hf
  have ha := h.orbit_round_square hz hp hq hw he
  have ht := h.modulus_square_high hz hs hf hh
  have hu := (h.step_resets (by omega) (by omega) hs hf).1
  omega

end A211384Rounding
#print axioms A211384Rounding.Peak.orbit_round_square
#print axioms A211384Rounding.Peak.orbit_round_descent
