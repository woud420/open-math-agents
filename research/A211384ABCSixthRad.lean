import Mathlib.Tactic

/-!
# Radical transfer from a sixth-power identity

For FG=RZ⁶, multiplicity one in L is impossible away from the
coefficients if L divides F and L⁶ meets F,G in at most the
second and third powers of L. Likewise primes of F of multiplicity
below six must occur in R or also in G.
-/

namespace A211384ABC.SixthRad
open Finset

set_option maxHeartbeats 1200000

private theorem radical {N K d : ℕ} (hk : 0<K)
    (h : ∀ p ∈ N.primeFactors, d ≤ K.factorization p) :
    (∏ p ∈ N.primeFactors, p)^d ≤ K := by
  have h₀ : 0 < ∏ p ∈ N.primeFactors, p :=
    prod_pos fun _ hp => (Nat.prime_of_mem_primeFactors hp).pos
  apply Nat.le_of_dvd hk
  apply (Nat.factorization_le_iff_dvd (pow_pos h₀ _).ne' hk.ne').mp
  rw [Nat.factorization_pow,Nat.factorization_prod
    (fun _ hp => (Nat.prime_of_mem_primeFactors hp).ne_zero)]
  intro p
  rw [Finsupp.smul_apply, Finsupp.finsetSum_apply, smul_eq_mul]
  have he : (∑ q ∈ N.primeFactors, q.factorization p) =
      ∑ q ∈ N.primeFactors, if q = p then 1 else 0 := by
    apply sum_congr rfl
    intro q hq
    rw [(Nat.prime_of_mem_primeFactors hq).factorization,Finsupp.single_apply]
  rw [he,sum_ite_eq' _ p]
  by_cases hp : p ∈ N.primeFactors
  · simpa [hp] using h p hp
  simp [hp]

private theorem weight {F G R Z : ℕ} (hf : 0<F) (hg : 0<G) (he : F*G=R*Z^6) (p : ℕ) :
    F.factorization p+G.factorization p=R.factorization p+6*Z.factorization p := by
  have h₁ : 0 < R*Z^6 := he ▸ Nat.mul_pos hf hg
  have h₂ := congrArg (fun x : ℕ => x.factorization p) he
  change (F*G).factorization p = (R*Z^6).factorization p at h₂
  rw [Nat.factorization_mul hf.ne' hg.ne',
    Nat.factorization_mul (Nat.pos_of_mul_pos_right h₁).ne' (Nat.pos_of_mul_pos_left h₁).ne',
    Nat.factorization_pow,Finsupp.add_apply,Finsupp.add_apply,Finsupp.smul_apply,smul_eq_mul] at h₂
  exact h₂

theorem cubic {F G R Z : ℕ} (hf : 0<F) (hg : 0<G) (he : F*G=R*Z^6) :
    (∏ p ∈ F.primeFactors, p)^6 ≤ F*(R*Nat.gcd F G)^5 := by
  have hr := Nat.pos_of_mul_pos_right (show 0<R*Z^6 from he ▸ Nat.mul_pos hf hg)
  have hd : 0 < Nat.gcd F G := Nat.gcd_pos_of_pos_left G hf
  apply radical (by positivity)
  intro p hp
  have h₁ := (Nat.prime_of_mem_primeFactors hp).factorization_pos_of_dvd hf.ne'
    (Nat.dvd_of_mem_primeFactors hp)
  have h₂ := weight hf hg he p
  rw [Nat.factorization_mul hf.ne' (by positivity),Nat.factorization_pow,
    Nat.factorization_mul hr.ne' hd.ne',Nat.factorization_gcd hf.ne' hg.ne',
    Finsupp.add_apply,Finsupp.smul_apply,Finsupp.add_apply,Finsupp.inf_apply,smul_eq_mul]
  change 6 ≤ F.factorization p + 5*(R.factorization p + min (F.factorization p) (G.factorization p))
  omega

theorem linear {L F G R Z M₁ M₂ M₃ : ℕ} (hl : 0<L) (hf : 0<F) (hg : 0<G)
    (he : F*G=R*Z^6) (hm : L ∣ M₁*F) (hm' : 0<M₁)
    (h₂ : Nat.gcd (L^6) F ∣ M₂*L^2) (h₂' : 0<M₂)
    (h₃ : Nat.gcd (L^6) G ∣ M₃*L^3) (h₃' : 0<M₃) :
    (∏ p ∈ L.primeFactors, p)^2 ≤ M₁*M₂*M₃*R*L := by
  have hr := Nat.pos_of_mul_pos_right (show 0<R*Z^6 from he ▸ Nat.mul_pos hf hg)
  apply radical (by positivity)
  intro p hp
  have h₁ := (Nat.prime_of_mem_primeFactors hp).factorization_pos_of_dvd hl.ne'
    (Nat.dvd_of_mem_primeFactors hp)
  have h₄ := weight hf hg he p
  have h₅ := (Nat.factorization_le_iff_dvd hl.ne' (Nat.mul_pos hm' hf).ne').mpr hm p
  have h₆ := (Nat.factorization_le_iff_dvd (Nat.gcd_pos_of_pos_right _ hf).ne'
    (by positivity)).mpr h₂ p
  have h₇ := (Nat.factorization_le_iff_dvd (Nat.gcd_pos_of_pos_right _ hg).ne'
    (by positivity)).mpr h₃ p
  simp only [Nat.factorization_mul hm'.ne' hf.ne',Nat.factorization_mul h₂'.ne'
    (pow_pos hl 2).ne',Nat.factorization_mul h₃'.ne' (pow_pos hl 3).ne',
    Nat.factorization_mul (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos hm' h₂') h₃') hr).ne' hl.ne',
    Nat.factorization_mul (Nat.mul_pos (Nat.mul_pos hm' h₂') h₃').ne' hr.ne',
    Nat.factorization_mul (Nat.mul_pos hm' h₂').ne' h₃'.ne',Nat.factorization_mul hm'.ne' h₂'.ne',
    Nat.factorization_gcd (pow_pos hl 6).ne' hf.ne', Nat.factorization_gcd (pow_pos hl 6).ne' hg.ne',
    Nat.factorization_pow,Finsupp.add_apply,Finsupp.smul_apply,Finsupp.inf_apply,smul_eq_mul] at h₅ h₆ h₇ ⊢
  change min (6*L.factorization p) (F.factorization p) ≤ M₂.factorization p+2*L.factorization p at h₆
  change min (6*L.factorization p) (G.factorization p) ≤ M₃.factorization p+3*L.factorization p at h₇
  omega

end A211384ABC.SixthRad

#print axioms A211384ABC.SixthRad.cubic
#print axioms A211384ABC.SixthRad.linear
