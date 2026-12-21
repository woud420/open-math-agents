import A211384Track22FiniteOrbitMixedFree

/-!
# Descent for a small exceptional factor even at equal primes
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem Peak.orbit_mixed_high (h : Peak p q z) (hz : 27≤z)
    (hs : (test p q z).oneSided (a (z-1)+2)) (hf : (test p q z).fits (a (z-1)+2))
    (hh : a (z-1)<2*(slots p q z+1))
    (hi : 0< i) (hp : 64*(i*i)≤p) (hq : 32*(i*i)≤q) (hw : 8*i≤z-1)
    (hd : r∣z) (hr : 1<r) (hl : 3*r≤p) :
    a (z-1)^i<cofaceFree p z (z/r) := by
  have hr' := Nat.zero_lt_of_lt hr
  have ht := h.modulus_square_high hz hs hf hh
  rw [←(h.step_resets (by omega) (by omega) hs hf).1] at ht
  obtain ⟨x,rfl⟩ := hd
  rw [Nat.mul_div_cancel_left _ hr']
  apply Nat.lt_of_mul_lt_mul_left (a:=a (r*x-1)^i)
  rw [←Nat.mul_pow,←sq]
  exact lt_of_lt_of_le (Nat.pow_lt_pow_left ht hi.ne') (h.orbit_mixed_free hi hp hq hw hr hl)

theorem Peak.orbit_mixed_fail (h : Peak p q z) (hz : 27≤z)
    (hc : ¬Nat.Prime z)
    (hs : (test p q z).oneSided (a (z-1)+2))
    (hh : a (z-1)<2*(slots p q z+1))
    (hi : 0< i) (hp : 64*(i*i)≤p) (hq : 32*(i*i)≤q) (hw : 8*i≤z-1)
    (hd : r∣z) (hr : 1<r) (hl : 3*r≤p) (hu : cofaceFree p z (z/r)≤a (z-1)^i) :
    FailedComposite p q z ∧ Earlier (p*q*z) :=
  h.test_descent (by omega) hc fun hf=>not_lt_of_ge hu
    (h.orbit_mixed_high hz hs hf hh hi hp hq hw hd hr hl)

end A211384Rounding
#print axioms A211384Rounding.Peak.orbit_mixed_high
#print axioms A211384Rounding.Peak.orbit_mixed_fail
