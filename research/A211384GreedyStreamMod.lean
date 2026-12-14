import A211384GreedyStep
import Mathlib.Data.Nat.Prime.Factorial

/-!
# Checked prime cofactors for an executable eight-million scan
-/

namespace A211384StreamTest
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy

private theorem lcm_dvd_of_cofactors {n b : ℕ} (h : ∀ p ∈ n.primeFactors, a (n/p) ∣ b)
    (hn : 0 < n) : n.properDivisors.lcm a ∣ b := by
  apply Finset.lcm_dvd
  intro d hd
  obtain ⟨⟨c,hc⟩,hlt⟩ := Nat.mem_properDivisors.mp hd
  have hc1 : c ≠ 1 := by rintro rfl; simp_all
  obtain ⟨p, hpr, t, ht⟩ := Nat.exists_prime_and_dvd hc1
  have heq : n = (d*t)*p := by rw [hc, ht]; ac_rfl
  have hpm : p ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hpr,heq ▸ dvd_mul_left _ _,hn.ne'⟩
  refine dvd_trans (term_dvd ?_) (h p hpm)
  rw [heq, Nat.mul_div_cancel _ hpr.pos]
  exact dvd_mul_right _ _

set_option maxRecDepth 30000
set_option maxHeartbeats 8000000

def small := (Array.range 2829).map (fun p => decide p.Prime)
def factorial := Nat.factorial 2828

def prime (n : ℕ) : Bool :=
  if 2828 < n then Nat.gcd n factorial == 1
  else small[n]?.getD false

/-- Zero denotes a rejected certificate. A zero hint claims that the
remaining cofactor is prime. -/
def modulus (hint f : ℕ → ℕ) (n : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | i+1, m =>
    let q := hint m
    if q == 0 then
      if prime m then f (n/m) else 0
    else if prime q && m%q == 0 then
      Nat.lcm (f (n/q)) (modulus hint f n i (m/q))
    else 0

theorem prime_iff {n : ℕ} (hl : n ≤ 8000000) : prime n = true ↔ n.Prime := by
  unfold prime
  split
  next h =>
    simp only [beq_iff_eq,← Nat.coprime_iff_gcd_eq_one,factorial]
    constructor
    · intro hc
      refine Nat.prime_def_le_sqrt.mpr ⟨by omega,?_⟩
      intro d hd hs hdvd
      have h₂ := Nat.sqrt_lt.mpr (by omega : n < 2829*2829)
      have hdiv := Nat.dvd_factorial (by omega : 0 < d) (show d≤2828 by omega)
      have := Nat.eq_one_of_dvd_coprimes hc hdvd hdiv
      omega
    · exact fun hp => hp.coprime_iff_not_dvd.mpr fun hv => h.not_ge (hp.dvd_factorial.mp hv)
  next h =>
    simp [small,show n < 2829 by omega]

private theorem cofactor {n p : ℕ} (hn : 0 < n) (hp : p.Prime) (hd : p ∣ n) :
    n/p ∈ n.properDivisors :=
  Nat.mem_properDivisors.mpr ⟨Nat.div_dvd_of_dvd hd,Nat.div_lt_self hn hp.one_lt⟩

private theorem factors {hint f : ℕ → ℕ} {n : ℕ} (hn : 0 < n) (hu : n ≤ 8000000)
    (hf : ∀ d ∈ n.properDivisors, f d = a d) (i m : ℕ) (hm : m ∣ n)
    (ht : modulus hint f n i m ≠ 0) :
    modulus hint f n i m ∣ n.properDivisors.lcm a ∧
    ∀ p : ℕ, p.Prime → p ∣ m → a (n/p) ∣ modulus hint f n i m := by
  have hm0 := Nat.pos_of_dvd_of_pos hm hn
  have hml := Nat.le_of_dvd hn hm
  induction i generalizing m with
  | zero => simp [modulus] at ht
  | succ i ih =>
    rw [modulus] at ht ⊢
    by_cases hq0 : (hint m == 0) = true
    · rw [if_pos hq0] at ht ⊢
      split at ht
      · next hp =>
        rw [if_pos hp]
        have hp' := (prime_iff (by omega : m ≤ 8000000)).mp hp
        have hmem := cofactor hn hp' hm
        rw [hf _ hmem]
        refine ⟨Finset.dvd_lcm hmem,fun p hpr hpd => ?_⟩
        rw [(Nat.prime_dvd_prime_iff_eq hpr hp').mp hpd]
      · contradiction
    · rw [if_neg hq0] at ht ⊢
      split at ht
      · next h =>
        rw [if_pos h]
        obtain ⟨hq,hd⟩ := Bool.and_eq_true _ _ |>.mp h
        have hdm := Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp hd)
        have hq' := (prime_iff ((Nat.le_of_dvd hm0 hdm).trans (by omega : m ≤ 8000000))).mp hq
        have hmem := cofactor hn hq' (hdm.trans hm)
        have hdiv := (Nat.div_dvd_of_dvd hdm).trans hm
        have hne : modulus hint f n i (m/hint m) ≠ 0 :=
          fun h => ht (Nat.lcm_eq_zero_iff.mpr (.inr h))
        obtain ⟨hu',hl'⟩ := ih _ hdiv hne (Nat.pos_of_dvd_of_pos hdiv hn) (Nat.le_of_dvd hn hdiv)
        rw [hf _ hmem]
        refine ⟨Nat.lcm_dvd (Finset.dvd_lcm hmem) hu',fun p hpr hpd => ?_⟩
        have h := hpd.trans (dvd_of_eq (Nat.mul_div_cancel' hdm).symm)
        rcases hpr.dvd_mul.mp h with h|h
        · rw [(Nat.prime_dvd_prime_iff_eq hpr hq').mp h]
          exact Nat.dvd_lcm_left ..
        · exact (hl' p hpr h).trans (Nat.dvd_lcm_right ..)
      · contradiction

theorem modulus_eq {hint f : ℕ → ℕ} {n : ℕ} (hn : 0 < n) (hu : n ≤ 8000000)
    (hf : ∀ d ∈ n.properDivisors, f d = a d) (ht : modulus hint f n 24 n ≠ 0) :
    modulus hint f n 24 n = n.properDivisors.lcm a := by
  obtain ⟨h,h'⟩ := factors hn hu hf 24 n dvd_rfl ht
  exact Nat.dvd_antisymm h (lcm_dvd_of_cofactors (fun p hp =>
    h' p (Nat.prime_of_mem_primeFactors hp) (Nat.dvd_of_mem_primeFactors hp)) hn)

#print axioms modulus_eq
end A211384StreamTest
