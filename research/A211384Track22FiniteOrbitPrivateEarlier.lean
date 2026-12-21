import A211384Track22FiniteOrbitPrivateLocal

/-!
# Descent or a pair restriction at each earlier doubling jump
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem Peak.orbit_private_earlier (h : Peak p q z) (hz : 27≤z)
    (hc : ¬Nat.Prime z)
    (hs : (test p q z).oneSided (a (z-1)+2))
    (hh : a (z-1)<2*(slots p q z+1))
    (hi : 0< i) (hp : 576*(i*i)≤p) (hq : 300*(i*i)≤q) (hw : 24*i≤z-1)
    (hd : 0<d) (he : z=d*y) (hg : 300*i*d≤q) (hy : 1<y)
    (hl : multiplier (q*y)*orbitPrivateRest q z y*a (z-1)<a (z-1)^(i-2))
    (hn : ¬OrbitPrivateShape q z y) :
    FailedComposite p q z ∧ Earlier (p*q*z) :=
  h.test_descent (by omega) hc fun hf=>hn (h.orbit_private_local hz hs hf hh
    hi hp hq hw hd he hg hy hl)

theorem Peak.orbit_private_jump (h : Peak p q z) (hz : 27≤z)
    (hs : (test p q z).oneSided (a (z-1)+2)) (hf : (test p q z).fits (a (z-1)+2))
    (hh : a (z-1)<2*(slots p q z+1))
    (hi : 0< i) (hp : 576*(i*i)≤p) (hq : 300*(i*i)≤q) (hw : 24*i≤z-1)
    (hd : 0<d) (he : z=d*y) (hg : 300*i*d≤q) (hy : 1<y)
    (hu : 2*a (q*y-1)<a (q*y))
    (hl : orbitPrivateRest q z y*a (z-1)<a (z-1)^(i-2)) :
    OrbitPrivateShape q z y := by
  have h₀ := Nat.le_mul_of_pos_left i hi
  have h₁ := Nat.le_mul_of_pos_right q (Nat.zero_lt_of_lt hy)
  have h₂ := reset_large (show 3≤q*y by omega) hu
  have h₃ : multiplier (q*y)=1 := by rw [multiplier,h₂,Nat.div_self (modulus_pos _)]
  exact h.orbit_private_local hz hs hf hh hi hp hq hw hd he hg hy (by rwa [h₃,Nat.one_mul])

end A211384Rounding
#print axioms A211384Rounding.Peak.orbit_private_earlier
#print axioms A211384Rounding.Peak.orbit_private_jump
