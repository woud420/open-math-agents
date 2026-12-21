import A211384Track22FiniteOrbitMixedRest

/-!
# No square root or divisibility restriction in the simultaneous descent test
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem Peak.orbit_all_uniform (h : Peak p q z) (hz : 27≤z)
    (hs : (test p q z).oneSided (a (z-1)+2)) (hf : (test p q z).fits (a (z-1)+2))
    (hh : a (z-1)<2*(slots p q z+1))
    (hi : 2≤ i)
    (hp : 144*(i*i)≤p) (hq : 72*(i*i)≤q) (hw : 12*i≤z-1)
    (hx : x∣z) (hl : x<z) :
    a (z-1)^(i-2)*Nat.gcd (a (q*x)) (a z)≤trimFuel q z x := by
  obtain ⟨ha,_,hb⟩ := h.step_resets (by omega) (by omega) hs hf
  have ht := h.modulus_square_high hz hs hf hh
  rw [←ha] at ht
  exact h.orbit_mixed_rest hi hp hq hw hx hl ht.le hb

theorem Peak.orbit_all_descent (h : Peak p q z) (hz : 27≤z)
    (hc : ¬Nat.Prime z)
    (hs : (test p q z).oneSided (a (z-1)+2))
    (hh : a (z-1)<2*(slots p q z+1))
    (hi : 2≤ i)
    (hp : 144*(i*i)≤p) (hq : 72*(i*i)≤q) (hw : 12*i≤z-1)
    (hx : x∣z) (hl : x<z)
    (ht : trimFuel q z x<a (z-1)^(i-2)*Nat.gcd (a (q*x)) (a z)) :
    FailedComposite p q z ∧ Earlier (p*q*z) :=
  h.test_descent (by omega) hc fun hf=>not_lt_of_ge
    (h.orbit_all_uniform hz hs hf hh hi hp hq hw hx hl) ht

end A211384Rounding
#print axioms A211384Rounding.Peak.orbit_all_uniform
#print axioms A211384Rounding.Peak.orbit_all_descent
