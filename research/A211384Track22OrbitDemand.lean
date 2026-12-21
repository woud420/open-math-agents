import A211384Track22OrbitDropRate

/-!
# One orientation works at every admissible deletion and scale
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

def OrbitDemand (p q z b : Nat) :=
  ∀ r x, z=r*x → 1<r → 0<x →
    (∀ i, 2*(2+i)≤p → 4*((2+i)*(2+i))*r≤q → b^(i+1)<cofaceFree q z x) ∧
    (∀ i s, 0< i → p=2*i+1 → 2*(p-1)*((i+1)*2^s)*r≤q →
      b^(i*s+1)<cofaceFree q z x)

theorem Peak.orbit_demand (h : Peak p q z) (hz : 3≤z)
    (hd : Q p z*b<Q p (z-1)) : OrbitDemand p q z b := by
  intro r x he hr hx
  subst z
  rw [←Nat.one_mul (Q p (r*x-1))] at hd
  constructor
  · intro i hp hq
    have ha := h.walk_factor hr hx hz hp hq hd
    rwa [Nat.one_pow,Nat.one_mul] at ha
  intro i s hi he hq
  have ha := h.slow_factor hr hx hz hi he hq hd
  rwa [Nat.one_pow,Nat.one_mul] at ha

theorem Peak.orbit_demands (h : Peak p q z) (hz : 27≤z)
    (hs : (test p q z).oneSided (a (z-1)+2)) (hf : (test p q z).fits (a (z-1)+2))
    (hb : 0<b) (hj : 5*b≤slots p q z) (hy : 5*b≤a (z-1)) :
    OrbitDemand p q z b ∨ OrbitDemand q p z b :=
  (h.orbit_drop_sides hz hs hf hb hj hy).imp
    (h.orbit_demand (by omega)) (h.symm.orbit_demand (by omega))

end A211384Rounding
#print axioms A211384Rounding.Peak.orbit_demand
#print axioms A211384Rounding.Peak.orbit_demands
