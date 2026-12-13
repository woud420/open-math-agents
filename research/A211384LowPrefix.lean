import A211384LowTail

/-!
# Exact mass before and after a chosen divisor

Let M be any divisor of B=a(p²−1), e.g. M=a((p²−1)/2).
The low primes in B supported on M contribute gcd(mass(B,S,k),M).
The other primes contribute exactly mass(B/M,S·M,k). This formula
retains their multiplicities in B without dividing away shared support.
-/

namespace A211384LowMass
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1
open A211384Prefix A211384Research Finset

set_option maxHeartbeats 1500000
set_option exponentiation.threshold 400

theorem split_divisor {B R M S k : ℕ} (hm : 0 < M) (hr : 0 < R) (hs : 0 < S)
    (hb : B = R*M) :
    mass B S k = (mass B S k).gcd M * mass R (S*M) k := by
  have hb' := Nat.mul_pos hr hm
  have h : (light B S k).filter (fun i => ¬ i ∣ M) = light R (S*M) k := by
    ext r
    constructor
    · intro hmem
      obtain ⟨h₁,h₂⟩ := mem_filter.mp hmem
      obtain ⟨hp,hd,ho,hk⟩ := mem hs h₁
      rw [hb] at hd hk
      have h₃ := (hp.dvd_mul.mp hd).resolve_right h₂
      have h₄ : ¬r ∣ S*M := fun h => h₂ ((hp.dvd_mul.mp h).resolve_left ho)
      exact light_of_dvd hp (inherit hb' (dvd_mul_right ..) hp h₃ h₄ hk)
    intro hmem
    obtain ⟨hp,hd,ho,hk⟩ := mem (Nat.mul_pos hs hm) hmem
    have h₂ : ¬r ∣ M := fun h => ho (dvd_mul_of_dvd_right h _)
    have h₃ : ¬r ∣ S := fun h => ho (dvd_mul_of_dvd_left h _)
    have h₄ : (R*M).factorization r ≤ k := by
      rw [Nat.factorization_mul hr.ne' hm.ne',Finsupp.add_apply,
        Nat.factorization_eq_zero_of_not_dvd h₂,add_zero]
      exact hk
    rw [hb]
    exact mem_filter.mpr ⟨light_of_dvd hp (inherit hb' dvd_rfl hp
      (dvd_mul_of_dvd_left hd _) h₃ h₄),h₂⟩
  have h₀ := Finset.prod_filter_mul_prod_filter_not (light B S k) (· ∣ M) (fun i => i)
  rw [h] at h₀
  have h₁ : (mass B S k).gcd M = ∏ r ∈ (light B S k).filter (· ∣ M), r := by
    let v := (light B S k).filter (· ∣ M)
    have hd : (∏ i ∈ v, i) ∣ M := by
      apply dvd_trans _ (Nat.prod_primeFactors_dvd M)
      apply Finset.prod_dvd_prod_of_subset
      intro r hmem
      obtain ⟨h₁,h₂⟩ := mem_filter.mp hmem
      exact Nat.mem_primeFactors.mpr ⟨(mem hs h₁).1,h₂,hm.ne'⟩
    have hc : M.Coprime (mass R (S*M) k) := by
      apply Nat.coprime_of_dvd
      intro r hp hd hv
      exact (mem (Nat.mul_pos hs hm) (light_of_dvd hp hv)).2.2.1 (dvd_mul_of_dvd_right hd _)
    have ht : mass B S k = (∏ i ∈ v, i)*mass R (S*M) k := h₀.symm
    conv_lhs => rw [ht]
    apply Nat.dvd_antisymm
    · exact (hc.of_dvd_left (Nat.gcd_dvd_right ..)).dvd_of_dvd_mul_right (Nat.gcd_dvd_left ..)
    exact Nat.dvd_gcd (dvd_mul_right ..) hd
  rw [h₁]
  exact h₀.symm

theorem independent {A x y z : ℕ} (h : A < (x*(y*z))^100) :
    A < x^300 ∨ A < y^300 ∨ A < z^300 := by
  by_contra! hn
  have hh := Nat.pow_lt_pow_left h (by decide : 3 ≠ 0)
  rw [← pow_mul,mul_pow,mul_pow] at hh
  have hm := Nat.mul_le_mul hn.1 (Nat.mul_le_mul hn.2.1 hn.2.2)
  rw [← sq A,← pow_succ'] at hm
  exact hh.not_ge hm

theorem any_divisor {p U M R k : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p)
    (ha : a (p^2) = a p*U) (hu : a (p^2) = a (p^2-1)+1)
    (hb : a (p^2-1) = R*M)
    (h : a (p^2) < mass (a (p^2)*a (p^2-1)) (a p*a (p-1)) k ^ 100) :
    let S := a p*a (p-1)
    let W := mass (a (p^2-1)) S k
    a (p^2) < (mass U S k)^300 ∨
      a (p^2) < (W.gcd M)^300 ∨
      a (p^2) < (mass R (S*M) k)^300 := by
  intro S W
  have hp₂ : 9 ≤ p^2 := by nlinarith
  have hx := positive _ hp.pos
  have hy := positive (p-1) (by omega)
  have hb' := positive (p^2-1) (by omega)
  have hpos : 0 < R*M := by rw [← hb]; exact hb'
  rw [outside_eq (positive _ (by omega)) hb' hx hy ha hu,
    split_divisor (Nat.pos_of_mul_pos_left hpos) (Nat.pos_of_mul_pos_right hpos)
      (Nat.mul_pos hx hy) hb] at h
  exact independent h

end A211384LowMass
