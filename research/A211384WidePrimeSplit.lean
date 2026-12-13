import A211384WidePrimeRetained

/-!
# Separating the first prime term from its strict multiples

At n=qt the simple-prime contribution is supplied by a(q) and
rounding factors at strict multiples qj. Only primes missing a(q)
and all divisor terms through p are counted at strict multiples.
-/

namespace A211384Wide
open A211384ABC Filter Finset A211384Research
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1
open A211384LowMass (round before)
set_option maxHeartbeats 2200000

variable {p q t v : ℕ}

def headMass (p q t : ℕ) := mass (a q) (earlyCost (q*t) p) 1
def tailMass (p q t : ℕ) := mass (a (q*t)) (earlyCost (q*t) p*a q) 1

theorem late_split (hq : 0<q) (ht : 0<t) :
    lateCharge (q*t) p ∣ headMass p q t * tailMass p q t := by
  apply A211384LowMass.mass_dvd
  intro r hr
  obtain ⟨h₀,h₁,h₂,h₃⟩ := A211384LowMass.mem (early_pos _ _) hr
  have h₄ := pos _ (Nat.mul_pos hq ht)
  by_cases h : r∣a q
  · exact dvd_mul_of_dvd_left (A211384LowMass.inherit h₄ (term_dvd (dvd_mul_right ..))
      h₀ h h₂ h₃) _
  have hn := mt h₀.dvd_mul.mp (not_or.mpr ⟨h₂,h⟩)
  exact dvd_mul_of_dvd_right (A211384LowMass.inherit h₄ dvd_rfl h₀ h₁ hn h₃) _

theorem tail_dvd (hq : 0<q) (hv : a (q*t)=a q*v) :
    tailMass p q t ∣ v := by
  apply A211384LowMass.mass_dvd
  intro r hr
  obtain ⟨h₀,h₁,h₂,_⟩ := A211384LowMass.mem (Nat.mul_pos (early_pos _ _) (pos _ hq)) hr
  rw [hv] at h₁
  exact (h₀.dvd_mul.mp h₁).resolve_left fun h => h₂ (dvd_mul_of_dvd_right h _)

theorem tail_origin (hq₀ : p<q) (hq : q.Prime) (hp : 2≤p) (ht : 0<t) (ht' : t<p) :
    tailMass p q t ∣ ∏ j∈t.divisors.erase 1,
      mass (round (q*j)) (before (q*t) (q*j)) 1 := by
  apply A211384LowMass.mass_dvd
  intro r hr
  obtain ⟨h₀,h₁,h₂,h₃⟩ := A211384LowMass.mem (Nat.mul_pos (early_pos _ _) (pos _ hq.pos)) hr
  have h₄ := pos _ (Nat.mul_pos hq.pos ht)
  have hk := le_antisymm h₃ (h₀.factorization_pos_of_dvd h₄.ne' h₁)
  have he : ¬r∣earlyCost (q*t) p := fun h => h₂ (dvd_mul_of_dvd_left h _)
  obtain ⟨j,hj,hd,hb,hrj,_⟩ := source_factor hq ht ht' hp h₀ h₁ he hk
  have h₅ : j≠1 := by
    rintro rfl
    rw [mul_one] at hd
    exact h₂ (dvd_mul_of_dvd_right (hd.trans (A211384LowMass.round_dvd (by omega))) _)
  have h₆ : r∣mass (round (q*j)) (before (q*t) (q*j)) 1 :=
    A211384LowMass.inherit (Nat.succ_pos _) dvd_rfl h₀ hd hb hrj.le
  exact h₆.trans (dvd_prod_of_mem (fun j => mass (round (q*j)) (before (q*t) (q*j)) 1)
    (mem_erase.mpr ⟨h₅,hj⟩))

#print axioms late_split
#print axioms tail_dvd
#print axioms tail_origin
end A211384Wide
