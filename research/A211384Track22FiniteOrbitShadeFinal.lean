import A211384Track22FiniteOrbitShadeJoint

/-!
# A family of explicit bounds for a jump with no pair of short prime deletions
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem Peak.orbit_shade_reset_bound (h : Peak p q z) (hz : 27≤z)
    (hs : (test p q z).oneSided (a (z-1)+2)) (hf : (test p q z).fits (a (z-1)+2))
    (hh : a (z-1)<2*(slots p q z+1))
    (hi : 0< i) (hp : 576*(i*i)≤p) (hq : 300*(i*i)≤q) (hw : 24*i≤z-1)
    (hd : 0<d) (he : z=d*y) (hg : 300*i*d≤q) (hy : 1<y)
    (hc : ¬Nat.Prime y) (hk : 0<k)
    (hm : multiplier (q*y)=1) (ho : ¬OrbitPrivateShape q z y)
    (hb : (orbitShadeNear q z y k).card*k+1+k<(i-2)*k) :
    (q/d+1)^(orbitShadeNear q z y k).card*
      (q^k/d+1)^((i-2)*k-((orbitShadeNear q z y k).card*k+k))≤y := by
  let j := (i-2)*k-((orbitShadeNear q z y k).card*k+k+2)
  have hv : multiplier (q*y)^k≤a (Nat.sqrt y)^j := by
    rw [hm,Nat.one_pow]
    exact Nat.pow_pos (positive (Nat.sqrt_pos.mpr (by omega)))
  have ht := h.orbit_shade_far hz hs hf hh hi hp hq hw hd he hg hy hc hk hv
    (by unfold j;omega) ho
  rw [show (i-2)*k-((orbitShadeNear q z y k).card*k+k)=j+2 by unfold j;omega]
  exact orbit_shade_joint ht he hd (Nat.zero_lt_of_lt hy)

theorem Peak.orbit_shade_jump_bound (h : Peak p q z) (hz : 27≤z)
    (hs : (test p q z).oneSided (a (z-1)+2)) (hf : (test p q z).fits (a (z-1)+2))
    (hh : a (z-1)<2*(slots p q z+1))
    (hi : 0< i) (hp : 576*(i*i)≤p) (hq : 300*(i*i)≤q) (hw : 24*i≤z-1)
    (hd : 0<d) (he : z=d*y) (hg : 300*i*d≤q) (hy : 1<y)
    (hc : ¬Nat.Prime y) (hk : 0<k)
    (hm : 2*a (q*y-1)<a (q*y)) (ho : ¬OrbitPrivateShape q z y)
    (hb : (orbitShadeNear q z y k).card*k+1+k<(i-2)*k) :
    (q/d+1)^(orbitShadeNear q z y k).card*
      (q^k/d+1)^((i-2)*k-((orbitShadeNear q z y k).card*k+k))≤y := by
  have h₀ := Nat.le_mul_of_pos_left i hi
  have h₁ := Nat.le_mul_of_pos_right q (Nat.zero_lt_of_lt hy)
  have h₂ := reset_large (show 3≤q*y by omega) hm
  have h₃ : multiplier (q*y)=1 := by rw [multiplier,h₂,Nat.div_self (modulus_pos _)]
  exact h.orbit_shade_reset_bound hz hs hf hh hi hp hq hw hd he hg hy hc hk h₃ ho hb

theorem Peak.orbit_shade_final (h : Peak p q z) (hz : 27≤z)
    (hn : ¬Nat.Prime z)
    (hs : (test p q z).oneSided (a (z-1)+2))
    (hh : a (z-1)<2*(slots p q z+1))
    (hi : 0< i) (hp : 576*(i*i)≤p) (hq : 300*(i*i)≤q) (hw : 24*i≤z-1)
    (hd : 0<d) (he : z=d*y) (hg : 300*i*d≤q) (hy : 1<y)
    (hc : ¬Nat.Prime y) (hk : 0<k)
    (hm : 2*a (q*y-1)<a (q*y)) (ho : ¬OrbitPrivateShape q z y)
    (hb : (orbitShadeNear q z y k).card*k+1+k<(i-2)*k)
    (ht : y<(q/d+1)^(orbitShadeNear q z y k).card*
      (q^k/d+1)^((i-2)*k-((orbitShadeNear q z y k).card*k+k))) :
    FailedComposite p q z ∧ Earlier (p*q*z) :=
  h.test_descent (by omega) hn fun hf=>Nat.not_lt_of_ge
    (h.orbit_shade_jump_bound hz hs hf hh hi hp hq hw hd he hg hy hc hk hm ho hb) ht

end A211384Rounding
#print axioms A211384Rounding.Peak.orbit_shade_reset_bound
#print axioms A211384Rounding.Peak.orbit_shade_jump_bound
#print axioms A211384Rounding.Peak.orbit_shade_final
