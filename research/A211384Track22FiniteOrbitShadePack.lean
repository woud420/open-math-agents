import A211384Track22FiniteOrbitShadeBase

/-!
# Repeated quotient bounds using interval overlap instead of the prime count
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

def orbitShadeCost (q z y : Nat) (S : Finset Nat) :=
  ∏ r∈S,cofaceFree q z (y/r)

theorem Prior.orbit_shade_pack (h : Prior n)
    (hq : 1<q) (ho : ¬2∣q) (hz : 1<z) (hn : z≤n)
    (hd : y∣z) (hy : 1<y) (hc : ¬Nat.Prime y)
    {S : Finset Nat} (hs : S⊆y.primeFactors)
    (hk : 0<k) (ha : ∀ r∈S,q^k*(y/r)<z)
    (hw : ScaleWidth (q^k) (orbitShadeBase y S) (j+1)) :
    orbitShadeCost q z y S^k*a (Nat.sqrt y)^j≤a (z-1)^(j+1) := by
  have hz' := Nat.zero_lt_of_lt hz
  have hp := Nat.zero_lt_of_lt hq
  have hb := Nat.lt_of_lt_of_le (Nat.sqrt_lt_self hy) (Nat.le_of_dvd hz' hd)
  have ht := hw.roots (Nat.one_lt_pow hk.ne' hq)
    (z:=z-1) (b:=Nat.sqrt y) (by
      intro x hx
      obtain ⟨r,hr,rfl⟩ := Finset.mem_image.mp hx
      exact ⟨(tie_mass_div (hs hr)).1,by have := ha r hr;omega⟩)
    (by omega) (by omega) (fun _ hx _ hu hl=>orbit_shade_roots hs hx hu hl)
  rw [orbit_shade_image hs] at ht
  apply le_trans _ ht
  apply Nat.mul_le_mul_right
  rw [orbitShadeCost,←Finset.prod_pow]
  apply Finset.prod_le_prod'
  intro r hr
  have h₀ := (tie_mass_div (hs hr)).1
  obtain ⟨hr',hd',_⟩ := Nat.mem_primeFactors.mp (hs hr)
  have h₁ : 1<y/r := by
    by_contra! hw'
    have h₂ := Nat.mul_div_cancel' hd'
    rw [show y/r=1 by omega,Nat.mul_one] at h₂
    exact hc (h₂ ▸ hr')
  exact h.orbit_shade_step hp ho h₁ (dvd_trans (Nat.div_dvd_of_dvd hd') hd)
    (lt_of_lt_of_le (ha r hr) hn)

end A211384Rounding
#print axioms A211384Rounding.Prior.orbit_shade_pack
