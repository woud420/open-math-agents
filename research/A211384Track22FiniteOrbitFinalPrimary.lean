import A211384Track22FiniteOrbitFinalLcm
import A211384Track22OrbitFinalPart

/-!
# Two nontrivial coprime divisors of a number supported on two primes
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem orbit_final_primary (hx : 0<x) (hd : x.primeFactors.card≤2)
    (hu : u∣x) (hv : v∣x) (hc : Nat.Coprime u v)
    (hu' : 1<u) (hv' : 1<v) :
    ∃ r s j k, Nat.Prime r ∧ Nat.Prime s ∧ r≠s ∧ 0<j ∧ 0<k ∧ u=r^j ∧ v=s^k := by
  obtain ⟨r,hr,hr'⟩ := Nat.exists_prime_and_dvd (by omega : u≠1)
  obtain ⟨s,hs,hs'⟩ := Nat.exists_prime_and_dvd (by omega : v≠1)
  have hn : r≠s := by
    rintro rfl
    have := Nat.dvd_gcd hr' hs'
    rw [hc.gcd_eq_one] at this
    exact hr.ne_one (Nat.eq_one_of_dvd_one this)
  have hm : ({r,s} : Finset Nat)⊆x.primeFactors := by
    intro t ht
    simp only [Finset.mem_insert,Finset.mem_singleton] at ht
    rcases ht with rfl|rfl
    · exact Nat.mem_primeFactors.mpr ⟨hr,Nat.dvd_trans hr' hu,hx.ne'⟩
    exact Nat.mem_primeFactors.mpr ⟨hs,Nat.dvd_trans hs' hv,hx.ne'⟩
  have he := Finset.eq_of_subset_of_card_le hm (by rw [Finset.card_pair hn];exact hd)
  have h₁ : u.primeFactors={r} := by
    ext t
    rw [Finset.mem_singleton]
    refine ⟨fun ht=>?_,fun h=>h ▸ Nat.mem_primeFactors.mpr ⟨hr,hr',by omega⟩⟩
    have h₀ := Nat.primeFactors_mono hu hx.ne' ht
    rw [←he,Finset.mem_insert,Finset.mem_singleton] at h₀
    refine h₀.resolve_right fun h=>hs.ne_one ?_
    subst t
    have := Nat.dvd_gcd (Nat.mem_primeFactors.mp ht).2.1 hs'
    rw [hc.gcd_eq_one] at this
    exact Nat.eq_one_of_dvd_one this
  have h₂ : v.primeFactors={s} := by
    ext t
    rw [Finset.mem_singleton]
    refine ⟨fun ht=>?_,fun h=>h ▸ Nat.mem_primeFactors.mpr ⟨hs,hs',by omega⟩⟩
    have h₀ := Nat.primeFactors_mono hv hx.ne' ht
    rw [←he,Finset.mem_insert,Finset.mem_singleton] at h₀
    refine h₀.resolve_left fun h=>hr.ne_one ?_
    subst t
    have := Nat.dvd_gcd hr' (Nat.mem_primeFactors.mp ht).2.1
    rw [hc.gcd_eq_one] at this
    exact Nat.eq_one_of_dvd_one this
  have h₃ := Nat.prod_primeFactors_pow_factorization (show u≠0 by omega)
  have h₄ := Nat.prod_primeFactors_pow_factorization (show v≠0 by omega)
  rw [h₁,Finset.prod_singleton] at h₃
  rw [h₂,Finset.prod_singleton] at h₄
  exact ⟨r,s,u.factorization r,v.factorization s,hr,hs,hn,by
    by_contra! hl
    rw [show u.factorization r=0 by omega,Nat.pow_zero] at h₃
    omega,by
    by_contra! hl
    rw [show v.factorization s=0 by omega,Nat.pow_zero] at h₄
    omega,h₃,h₄⟩

end A211384Rounding
#print axioms A211384Rounding.orbit_final_primary
