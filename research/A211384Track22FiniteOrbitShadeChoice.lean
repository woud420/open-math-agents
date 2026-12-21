import A211384Track22FiniteOrbitShadeShape

/-!
# A jump forces either short primes or many large primes in one interval
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem Peak.orbit_shade_choice (h : Peak p q z) (hz : 27≤z)
    (hs : (test p q z).oneSided (a (z-1)+2)) (hf : (test p q z).fits (a (z-1)+2))
    (hh : a (z-1)<2*(slots p q z+1))
    (hi : 0< i) (hp : 576*(i*i)≤p) (hq : 300*(i*i)≤q) (hw : 24*i≤z-1)
    (hd : 0<d) (he : z=d*y) (hg : 300*i*d≤q) (hy : 1<y)
    (hm : multiplier (q*y)≤a (Nat.sqrt y)^j)
    (hj : j+5≤ i) :
    OrbitPrivateShape q z y ∨ OrbitShadeCluster q z y (j+2) := by
  by_cases hv : ScaleWidth q (orbitShadeBase y (orbitShade q z y)) (j+1)
  · exact .inl (h.orbit_shade_shape hz hs hf hh hi hp hq hw hd he hg hy hm hv hj)
  exact .inr (orbit_shade_cluster hv)

theorem Peak.orbit_shade_jump (h : Peak p q z) (hz : 27≤z)
    (hs : (test p q z).oneSided (a (z-1)+2)) (hf : (test p q z).fits (a (z-1)+2))
    (hh : a (z-1)<2*(slots p q z+1))
    (hi : 0< i) (hp : 576*(i*i)≤p) (hq : 300*(i*i)≤q) (hw : 24*i≤z-1)
    (hd : 0<d) (he : z=d*y) (hg : 300*i*d≤q) (hy : 1<y)
    (hm : 2*a (q*y-1)<a (q*y)) (hj : 5≤ i) :
    OrbitPrivateShape q z y ∨ OrbitShadeCluster q z y (i-3) := by
  have h₀ := Nat.le_mul_of_pos_left i hi
  have h₁ := Nat.le_mul_of_pos_right q (Nat.zero_lt_of_lt hy)
  have h₂ := reset_large (show 3≤q*y by omega) hm
  have h₃ : multiplier (q*y)=1 := by rw [multiplier,h₂,Nat.div_self (modulus_pos _)]
  rw [show i-3=i-5+2 by omega]
  exact h.orbit_shade_choice hz hs hf hh hi hp hq hw hd he hg hy
    (by rw [h₃];exact Nat.pow_pos (positive (Nat.sqrt_pos.mpr (by omega)))) (by omega)

theorem Peak.orbit_shade_descent (h : Peak p q z) (hz : 27≤z)
    (hc : ¬Nat.Prime z)
    (hs : (test p q z).oneSided (a (z-1)+2))
    (hh : a (z-1)<2*(slots p q z+1))
    (hi : 0< i) (hp : 576*(i*i)≤p) (hq : 300*(i*i)≤q) (hw : 24*i≤z-1)
    (hd : 0<d) (he : z=d*y) (hg : 300*i*d≤q) (hy : 1<y)
    (hm : multiplier (q*y)≤a (Nat.sqrt y)^j)
    (hj : j+5≤ i) (hu : ¬OrbitPrivateShape q z y) (hv : ¬OrbitShadeCluster q z y (j+2)) :
    FailedComposite p q z ∧ Earlier (p*q*z) :=
  h.test_descent (by omega) hc fun hf=>hv ((h.orbit_shade_choice hz hs hf hh hi hp hq hw
    hd he hg hy hm hj).resolve_left hu)

end A211384Rounding
#print axioms A211384Rounding.Peak.orbit_shade_choice
#print axioms A211384Rounding.Peak.orbit_shade_jump
#print axioms A211384Rounding.Peak.orbit_shade_descent
