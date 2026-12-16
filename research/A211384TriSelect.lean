import A211384TriCofactors

/-!
# A largest exponent among the maximal proper divisors
-/
namespace A211384Greedy
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC
set_option maxHeartbeats 2000000

open A211384Drop

variable {n p q r s u v : ℕ}

theorem at_cofactor (hn : 3 ≤ n) (hp : p.Prime) :
    ∃ q ∈ n.primeFactors, (a (n/q)).factorization p = (M n).factorization p := by
  have h₀ : n.primeFactors.Nonempty := by
    obtain ⟨q,hq,hd⟩ := Nat.exists_prime_and_dvd (show n≠1 by omega)
    exact ⟨q,Nat.mem_primeFactors.mpr ⟨hq,hd,by omega⟩⟩
  obtain ⟨q,hq,hmax⟩ := Finset.exists_max_image n.primeFactors
    (fun r => (a (n/r)).factorization p) h₀
  have h₁ (r : ℕ) (hr : r ∈ n.primeFactors) : 0 < a (n/r) := by
    obtain ⟨h,h',_⟩ := Nat.mem_primeFactors.mp hr
    exact pos _ (Nat.div_pos (Nat.le_of_dvd (by omega) h') h.pos)
  let L := fun r => a (n/r) / p^((a (n/r)).factorization p)
  have h₂ (r : ℕ) (hr : r ∈ n.primeFactors) :
      p^((a (n/r)).factorization p)*L r=a (n/r) :=
    Nat.mul_div_cancel' ((hp.pow_dvd_iff_le_factorization (h₁ r hr).ne').mpr le_rfl)
  have h₃ : M n ∣ (a (n/q)) * ∏ r ∈ n.primeFactors, L r := by
    apply from_cofactors (by omega)
    intro r hr
    have h₄ := Nat.mul_dvd_mul ((hp.pow_dvd_iff_le_factorization (h₁ q hq).ne').mpr (hmax r hr))
      (Finset.dvd_prod_of_mem L hr)
    rwa [h₂ r hr] at h₄
  have h₄ : p.Coprime (∏ r ∈ n.primeFactors, L r) := by
    apply Nat.Coprime.prod_right
    intro r hr
    apply hp.coprime_iff_not_dvd.mpr
    intro h
    have h₅ := Nat.mul_dvd_mul_left (p^(a (n/r)).factorization p) h
    rw [h₂ r hr,←pow_succ] at h₅
    have := (hp.pow_dvd_iff_le_factorization (h₁ r hr).ne').mp h₅
    omega
  refine ⟨q,hq,le_antisymm ?_ ?_⟩
  · obtain ⟨hl,hd,_⟩ := Nat.mem_primeFactors.mp hq
    exact (Nat.factorization_le_iff_dvd (h₁ q hq).ne' (modulus_pos hn).ne').mpr
      (Finset.dvd_lcm (f:=a) (Nat.mem_properDivisors.mpr
        ⟨Nat.div_dvd_of_dvd hd,Nat.div_lt_self (by omega) hl.one_lt⟩)) p
  exact (hp.pow_dvd_iff_le_factorization (h₁ q hq).ne').mp
    ((h₄.pow_left _).dvd_of_dvd_mul_right
      (((hp.pow_dvd_iff_le_factorization (modulus_pos hn).ne').mpr le_rfl).trans h₃))

theorem select_bound (hn : 3 ≤ n) (hq : q ∈ n.primeFactors)
    (hm : (a (n/q)).factorization p=(M n).factorization p)
    (hu : 0 < u) (hv : 0 < v) (h : a (u*n) ∣ v*M n) :
    (mult u (n/q)).factorization p ≤ v.factorization p := by
  obtain ⟨hr,hd,_⟩ := Nat.mem_primeFactors.mp hq
  have hl := Nat.div_pos (Nat.le_of_dvd (by omega : 0<n) hd) hr.pos
  have h₁ : a (u*(n/q)) ∣ v*M n :=
    (term_dvd (Nat.mul_dvd_mul_left u (Nat.div_dvd_of_dvd hd))).trans h
  rw [mult_eq] at h₁
  have h₂ := (Nat.factorization_le_iff_dvd (Nat.mul_pos (hu.trans_le (mult_lower hl u))
    (pos _ hl)).ne' (Nat.mul_pos hv (modulus_pos hn)).ne').mpr h₁ p
  rw [Nat.factorization_mul (hu.trans_le (mult_lower hl u)).ne' (pos _ hl).ne',
    Nat.factorization_mul hv.ne' (modulus_pos hn).ne',Finsupp.add_apply,Finsupp.add_apply,hm] at h₂
  omega

end A211384Greedy
#print axioms A211384Greedy.at_cofactor
#print axioms A211384Greedy.select_bound
