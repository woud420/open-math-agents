import A211384Track22OrbitPaid

/-!
# Simultaneous upper and lower bounds on the same exceptional factors
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

def OrbitPrice (q z b : Nat) :=
  ∀ r x, z=r*x → 1<r → ∀ t, q*x≤2^t*(z-1) →
    cofaceFree q z x*Nat.gcd (a (q*x)) (a z)*(b*a (z-1))^t≤
      a (3*(z-1))^t*a (z-1)

theorem Peak.orbit_demand_price (h : Peak p q z) (hz : 27≤z)
    (hp : 60≤p) (hq : 60≤q) (hd : Q p z*b<Q p (z-1)) (hb : 0<b) :
    OrbitDemand p q z b ∧ OrbitPrice q z b := by
  refine ⟨h.orbit_demand (by omega) hd,?_⟩
  intro r x he hr t ht
  subst z
  rw [←Nat.one_mul (Q p (r*x-1))] at hd
  have hh := h.orbit_paid hp hq (by omega) hr hd hb ht
  rwa [Nat.one_mul] at hh

theorem Peak.orbit_demand_price_either (h : Peak p q z) (hz : 27≤z)
    (hs : (test p q z).oneSided (a (z-1)+2)) (hf : (test p q z).fits (a (z-1)+2))
    (hp : 60≤p) (hq : 60≤q)
    (hb : 0<b) (hj : 5*b≤slots p q z) (hy : 5*b≤a (z-1)) :
    (OrbitDemand p q z b ∧ OrbitPrice q z b) ∨
    (OrbitDemand q p z b ∧ OrbitPrice p z b) := by
  rcases h.orbit_drop_sides hz hs hf hb hj hy with hd|hd
  · exact .inl (h.orbit_demand_price hz hp hq hd hb)
  exact .inr (h.symm.orbit_demand_price hz hq hp hd hb)

end A211384Rounding
#print axioms A211384Rounding.Peak.orbit_demand_price
#print axioms A211384Rounding.Peak.orbit_demand_price_either
