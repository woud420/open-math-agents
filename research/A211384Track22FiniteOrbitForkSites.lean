import A211384Track22FiniteOrbitForkOrder

/-!
# Both earlier sources exceed the chosen threshold
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

def OrbitForkPair (q z y b r s : Nat) :=
  r∣y ∧ s∣y ∧ 1<r ∧ r<s ∧ s≤q*y/(z-1) ∧ r*s≤2*(q*y/(z-1)) ∧ Nat.Coprime r s ∧
  b<multiplier (q*(y/r)) ∧ b<multiplier (q*(y/s))

theorem Peak.orbit_fork_sites (h : Peak p q z) (hz : 27≤z)
    (hs : (test p q z).oneSided (a (z-1)+2)) (hf : (test p q z).fits (a (z-1)+2))
    (hh : a (z-1)<2*(slots p q z+1))
    (hi : 0< i) (hp : 576*(i*i)≤p) (hq : 300*(i*i)≤q) (hw : 24*i≤z-1)
    (hd : 0<d) (he : z=d*y) (hg : 300*i*d≤q)
    (ht : 0<t) (hl : t*a (z-1)<a (z-1)^(i-2))
    (hu : Nat.Prime u) (hv : Nat.Prime v)
    (hx : CornerIndex y x) (hw' : CornerIndex y w)
    (hx₀ : x=1 ∨ x∈orbitCodeSites q z b u) (hw₀ : w=1 ∨ w∈orbitCodeSites q z b v)
    (ha : cofaceFree q z y∣t*Nat.lcm (cofaceFree q z x) (cofaceFree q z w))
    (ho : y/x≤y/w) : OrbitForkPair q z y b (y/x) (y/w) := by
  have hy := Nat.pos_of_mul_pos_left (show 0<d*y by omega)
  have hq' := Nat.zero_lt_of_lt h.pair.right.large
  obtain ⟨hr,hs',h₁,h₂,h₃⟩ := h.orbit_fork_order hz hs hf hh hi hp hq hw hd he hg ht hl hx hw' ha ho
  refine ⟨Nat.div_dvd_of_dvd hx.2.2,Nat.div_dvd_of_dvd hw'.2.2,hr,hs',h₁,h₂,h₃,?_⟩
  rw [Nat.div_div_self hx.2.2 hy.ne',Nat.div_div_self hw'.2.2 hy.ne']
  have h₀ := (h.orbit_fork_span hz hs hf hh hi hp hq hw hd he hg ht hl hx hw' ha).1
  have hx' : x≠1 := by
    rintro rfl;rw [Nat.lcm_one_left] at h₀;exact hw'.2.1.ne h₀
  have hw₁ : w≠1 := by
    rintro rfl;rw [Nat.lcm_one_right] at h₀;exact hx.2.1.ne h₀
  exact ⟨(orbit_code_site hq' hu hx.1 (hx₀.resolve_left hx')).2.2.2,
    (orbit_code_site hq' hv hw'.1 (hw₀.resolve_left hw₁)).2.2.2⟩

end A211384Rounding
#print axioms A211384Rounding.Peak.orbit_fork_sites
