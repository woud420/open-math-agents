import A211384LowExact

/-!
# Concentration of the exact low-prime product

One of the two terminal quotients or a single maximal proper divisor
must supply a large contribution. Only nontrivial contributions enter
the exponent. A dominant modulus at p²−1 removes one more term.
-/

namespace A211384LowMass
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1
open A211384Prefix A211384Research Finset

set_option maxHeartbeats 1200000

def exactPart (N S k q : ℕ) := (mass (a N) S k).gcd (part N S k q)

def active (N S k : ℕ) := N.primeFactors.filter (fun q => 1 < exactPart N S k q)

def terminal (N S k : ℕ) := (mass (a N) S k).gcd (last N S k)

theorem active_prod (N S k : ℕ) :
    ∏ q ∈ N.primeFactors, exactPart N S k q =
      ∏ q ∈ active N S k, exactPart N S k q := by
  symm
  apply Finset.prod_subset (Finset.filter_subset ..)
  intro q hq hn
  have hh : ¬ 1 < exactPart N S k q := fun h => hn (mem_filter.mpr ⟨hq,h⟩)
  have hpos : 0 < exactPart N S k q := Nat.gcd_pos_of_pos_left _ (mass_pos ..)
  omega

private theorem dichotomy {I : Finset ℕ} {f : ℕ → ℕ} {A x : ℕ}
    (h : A < (x * ∏ q ∈ I, f q)^100) :
    A < x^(100*(I.card+1)) ∨ ∃ q ∈ I, A < (f q)^(100*(I.card+1)) := by
  by_contra! hn
  have hh := Nat.pow_lt_pow_left h (show I.card+1 ≠ 0 by omega)
  rw [← pow_mul,mul_pow,← Finset.prod_pow] at hh
  have hprod := Finset.prod_le_pow_card I (fun i => f i^(100*(I.card+1))) A hn.2
  have ht := Nat.mul_le_mul hn.1 hprod
  rw [mul_comm A,← pow_succ] at ht
  exact hh.not_ge ht

private theorem trichotomy {I : Finset ℕ} {f : ℕ → ℕ} {A x z : ℕ}
    (h : A < (x * (z * ∏ q ∈ I, f q))^100) :
    A < x^(100*(I.card+2)) ∨ A < z^(100*(I.card+2)) ∨
      ∃ q ∈ I, A < (f q)^(100*(I.card+2)) := by
  by_contra! hn
  have hh := Nat.pow_lt_pow_left h (show I.card+2 ≠ 0 by omega)
  rw [← pow_mul,mul_pow,mul_pow,← Finset.prod_pow] at hh
  have hprod := Finset.prod_le_pow_card I (fun i => f i^(100*(I.card+2))) A hn.2.2
  have ht := Nat.mul_le_mul hn.1 (Nat.mul_le_mul hn.2.1 hprod)
  rw [mul_comm A (A^I.card),← pow_succ,mul_comm A,← pow_succ] at ht
  exact hh.not_ge ht

theorem concentration {p U k : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p)
    (ha : a (p^2) = a p*U) (hu : a (p^2) = a (p^2-1)+1)
    (h : a (p^2) < mass (a (p^2)*a (p^2-1)) (a p*a (p-1)) k ^ 100) :
    let N := p^2-1
    let S := a p*a (p-1)
    let I := active N S k
    let j := 100*(I.card+2)
    a (p^2) < (mass U S k)^j ∨
      (modulus N ≤ a (N-1) ∧ a (p^2) < (terminal N S k)^j) ∨
      ∃ q ∈ I, a (p^2) < (exactPart N S k q)^j := by
  intro N S I j
  have h₁ := exact_maximal (k:=k) hp hp3 ha hu
  rw [h₁] at h
  change a (p^2) < (mass U S k *
    (terminal N S k * ∏ q ∈ N.primeFactors, exactPart N S k q))^100 at h
  rw [active_prod] at h
  rcases trichotomy h with h|h|h
  · exact Or.inl h
  · refine Or.inr (Or.inl ⟨?_,h⟩)
    by_contra! hlt
    have ht : terminal N S k = 1 := by rw [terminal,dominant hlt,Nat.gcd_one_right]
    rw [ht,one_pow] at h
    have := positive (p^2) (pow_pos hp.pos 2)
    omega
  exact Or.inr (Or.inr h)

theorem concentration_of_dominant {p U k : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p)
    (ha : a (p^2) = a p*U) (hu : a (p^2) = a (p^2-1)+1)
    (h : a (p^2) < mass (a (p^2)*a (p^2-1)) (a p*a (p-1)) k ^ 100)
    (hm : a (p^2-1-1) < modulus (p^2-1)) :
    let N := p^2-1
    let S := a p*a (p-1)
    let I := active N S k
    let j := 100*(I.card+1)
    a (p^2) < (mass U S k)^j ∨ ∃ q ∈ I, a (p^2) < (exactPart N S k q)^j := by
  intro N S I j
  have h₁ := exact_maximal (k:=k) hp hp3 ha hu
  rw [h₁] at h
  change a (p^2) < (mass U S k *
    (terminal N S k * ∏ q ∈ N.primeFactors, exactPart N S k q))^100 at h
  have ht : terminal N S k = 1 := by rw [terminal,dominant hm,Nat.gcd_one_right]
  rw [active_prod,ht,one_mul] at h
  exact dichotomy h

end A211384LowMass
