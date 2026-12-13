import A211384WidePrimeAlternatives

/-!
# Removing all small multiples together

Let D be any positive integer. All simple primes whose first
appearance at the final index qt occurs at qj with j dividing D
are contained in the single term a(qD). The rest enter at indices
qj with j dividing t but not D. If a(qD)²≤A, those remaining
primes contribute more than a quarter of the logarithmic height of A.
-/

namespace A211384Wide
open A211384ABC Filter Finset A211384Research
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1
open A211384LowMass (round before)
set_option maxHeartbeats 2200000

variable {p q t D : ℕ}

def deepMass (p q t D : ℕ) := mass (a (q*t)) (earlyCost (q*t) p*a (q*D)) 1

theorem deep_split (hq : 0<q) (ht : 0<t) :
    lateCharge (q*t) p ∣ a (q*D) * deepMass p q t D := by
  apply A211384LowMass.mass_dvd
  intro r hr
  obtain ⟨h₀,h₁,h₂,h₃⟩ := A211384LowMass.mem (early_pos _ _) hr
  have h₄ := pos _ (Nat.mul_pos hq ht)
  by_cases h : r∣a (q*D)
  · exact dvd_mul_of_dvd_left h _
  have hn := mt h₀.dvd_mul.mp (not_or.mpr ⟨h₂,h⟩)
  exact dvd_mul_of_dvd_right (A211384LowMass.inherit h₄ dvd_rfl h₀ h₁ hn h₃) _

theorem deep_source (hd : 0<D) (hq₀ : p<q) (hq : q.Prime) (hp : 2≤p) (ht : 0<t) (ht' : t<p) :
    deepMass p q t D ∣ ∏ j∈t.divisors.filter (fun j => ¬j∣D),
      mass (round (q*j)) (before (q*t) (q*j)) 1 := by
  apply A211384LowMass.mass_dvd
  intro r hr
  obtain ⟨h₀,h₁,h₂,h₃⟩ := A211384LowMass.mem
    (Nat.mul_pos (early_pos _ _) (pos _ (Nat.mul_pos hq.pos hd))) hr
  have h₄ := pos _ (Nat.mul_pos hq.pos ht)
  have hk := le_antisymm h₃ (h₀.factorization_pos_of_dvd h₄.ne' h₁)
  have he : ¬r∣earlyCost (q*t) p := fun h => h₂ (dvd_mul_of_dvd_left h _)
  obtain ⟨j,hj,hr',hb,hrj,_⟩ := source_factor hq ht ht' hp h₀ h₁ he hk
  have h₅ : ¬j∣D := by
    intro h
    have hj' := Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp hj).1 ht
    have hqj : 3≤q*j := (show 3≤q by omega).trans (Nat.le_mul_of_pos_right q hj')
    have h₆ := hr'.trans ((A211384LowMass.round_dvd hqj).trans
      (term_dvd (mul_dvd_mul (dvd_refl q) h)))
    exact h₂ (dvd_mul_of_dvd_right h₆ _)
  have h₆ : r∣mass (round (q*j)) (before (q*t) (q*j)) 1 :=
    A211384LowMass.inherit (Nat.succ_pos _) dvd_rfl h₀ hr' hb hrj.le
  exact h₆.trans (dvd_prod_of_mem (fun j => mass (round (q*j)) (before (q*t) (q*j)) 1)
    (mem_filter.mpr ⟨hj,h₅⟩))

theorem deep_large (hd : 0<D) (hq : 0<q) (ht : 0<t)
    (h : a (q*D)^2≤a (p^2))
    (hc : a (p^2)^3<lateCharge (q*t) p ^4) : a (p^2)<deepMass p q t D^4 := by
  by_contra! h'
  apply hc.not_ge
  apply (Nat.pow_le_pow_left (Nat.le_of_dvd
    (Nat.mul_pos (pos _ (Nat.mul_pos hq hd)) (show 0<deepMass p q t D from mass_pos ..))
    (deep_split hq ht)) _).trans
  rw [mul_pow,show 4=2*2 by decide,pow_mul (a _)]
  exact (Nat.mul_le_mul (Nat.pow_le_pow_left h _) h').trans_eq (by ring)

def deepSources (q t R : ℕ) := ∏ j∈t.divisors.filter (fun j => R<q*j),
  mass (round (q*j)) (before (q*t) (q*j)) 1

theorem deep_budget {R : ℕ} (hd : 0<D) (hq₀ : p<q) (hq : q.Prime)
    (hp : 2≤p) (ht : 0<t) (ht' : t<p)
    (h : a (q*D)^2≤a (p^2)) (hc : a (p^2)^3<lateCharge (q*t) p ^4)
    (he : ∀ j∈t.divisors, q*j≤R → j∣D) :
    a (p^2)<deepSources q t R ^ 4 := by
  have h₀ := deep_large hd hq.pos ht h hc
  have h₁ : deepMass p q t D ∣ deepSources q t R := by
    apply (deep_source hd hq₀ hq hp ht ht').trans
    apply Finset.prod_dvd_prod_of_subset
    intro j hj
    obtain ⟨hj,hj'⟩ := mem_filter.mp hj
    exact mem_filter.mpr ⟨hj,lt_of_not_ge (mt (he j hj) hj')⟩
  exact h₀.trans_le (Nat.pow_le_pow_left
    (Nat.le_of_dvd (show 0<deepSources q t R from prod_pos fun _ _ => mass_pos ..) h₁) 4)

#print axioms deep_source
#print axioms deep_budget
end A211384Wide
