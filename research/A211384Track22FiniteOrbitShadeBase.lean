import A211384Track22FiniteOrbitPrivateEarlier
import A211384Track22OrbitShadeStep
import A211384Track22FiniteScaleRoots

/-!
# Intervals contributed by deletions below the base
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

def orbitShade (q z y : Nat) :=
  y.primeFactors.filter fun r=>q*(y/r)<z

def orbitShadeBase (y : Nat) (S : Finset Nat) :=
  S.image (fun r=>y/r)

theorem orbit_shade_identity (_hq : 0<q) (hz : 0<z) (y : Nat) :
    orbitPrivateRest q z y=∏ r∈orbitShade q z y,cofaceFree q z (y/r) := by
  symm
  apply Finset.prod_subset
  · intro r hr
    obtain ⟨hr,h₀⟩ := Finset.mem_filter.mp hr
    exact Finset.mem_sdiff.mpr ⟨hr,fun he=>Nat.not_lt_of_ge h₀.le (Finset.mem_filter.mp he).2⟩
  intro r hr he
  obtain ⟨hr,hn⟩ := Finset.mem_sdiff.mp hr
  have h₁ : q*(y/r)≤z := le_of_not_gt fun h=>hn (Finset.mem_filter.mpr ⟨hr,h⟩)
  have h₂ : z≤q*(y/r) := le_of_not_gt fun h=>he (Finset.mem_filter.mpr ⟨hr,h⟩)
  rw [cofaceFree,le_antisymm h₁ h₂,rise_unit (positive hz) (dvd_refl _)]

theorem orbit_shade_image {S : Finset Nat} (hs : S⊆y.primeFactors) (f : Nat → Nat) :
    (∏ x∈orbitShadeBase y S,f x)=∏ r∈S,f (y/r) := by
  apply Finset.prod_image
  intro r hr s hs' he
  obtain ⟨_,hr₀,hy⟩ := Nat.mem_primeFactors.mp (hs hr)
  obtain ⟨_,hs₀,_⟩ := Nat.mem_primeFactors.mp (hs hs')
  exact (Nat.div_div_self hr₀ hy).symm.trans
    ((congrArg (fun j=>y/j) he).trans (Nat.div_div_self hs₀ hy))

theorem orbit_shade_roots {S : Finset Nat} (hs : S⊆y.primeFactors)
    (hx : x∈orbitShadeBase y S) (hw : w∈orbitShadeBase y S) (hl : x<w) :
    Nat.sqrt y≤w := by
  obtain ⟨r,hr,rfl⟩ := Finset.mem_image.mp hx
  obtain ⟨s,hs',rfl⟩ := Finset.mem_image.mp hw
  obtain ⟨hr',hr₀,_⟩ := Nat.mem_primeFactors.mp (hs hr)
  obtain ⟨hs₂,hs₀,_⟩ := Nat.mem_primeFactors.mp (hs hs')
  have h₁ : s<r := lt_of_not_ge fun hn=>Nat.not_le_of_gt hl (Nat.div_le_div_left hn hr'.pos)
  have hc := (Nat.coprime_primes hr' hs₂).mpr h₁.ne'
  have h₂ := hc.dvd_of_dvd_mul_left (show r∣s*(y/s) by rw [Nat.mul_div_cancel' hs₀];exact hr₀)
  have h₃ := Nat.le_of_dvd (tie_mass_div (hs hs')).1 h₂
  by_contra! h₄
  exact Nat.not_lt_of_ge (Nat.sqrt_le y) (lt_of_eq_of_lt (Nat.mul_div_cancel' hs₀).symm
    (Nat.mul_lt_mul_of_lt_of_lt (by omega) h₄))

end A211384Rounding
#print axioms A211384Rounding.orbit_shade_identity
#print axioms A211384Rounding.orbit_shade_image
#print axioms A211384Rounding.orbit_shade_roots
