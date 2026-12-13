import A211384LowSieve

/-!
# Exact bounds outside an initial set of maximal proper divisors

The low-prime product contributed by the terminal quotient and by
maximal proper divisors N/q with q>j divides a(N) divided by the lcm
of all a(N/i) for prime i≤j. In particular its product after removing
the half-index contribution divides the doubling quotient.
-/

namespace A211384LowMass
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1
open A211384Prefix A211384Research Finset

set_option maxHeartbeats 1400000

def past (N S k j : ℕ) :=
  terminal N S k * ∏ q ∈ N.primeFactors with j < q, exactPart N S k q

def through (N S k j : ℕ) :=
  ∏ q ∈ N.primeFactors with q ≤ j, exactPart N S k q

theorem split_at (N S k j : ℕ) (hn : 3 ≤ N) (hs : 0 < S) :
    mass (a N) S k = through N S k j * past N S k j := by
  conv_lhs => rw [slots hn hs]
  change terminal N S k * (∏ q ∈ N.primeFactors, exactPart N S k q) = _
  rw [← prod_filter_mul_prod_filter_not _ (fun i => i ≤ j),mul_left_comm]
  simp only [not_le,through,past]

theorem earlier_lcm (N j : ℕ) : smaller N (j+1) ∣ modulus N := by
  apply Finset.lcm_dvd
  intro q hq
  obtain ⟨hp,hd,hn⟩ := Nat.mem_primeFactors.mp (mem_filter.mp hq).1
  exact Finset.dvd_lcm (Nat.mem_properDivisors.mpr
    ⟨Nat.div_dvd_of_dvd hd,Nat.div_lt_self (by omega) hp.one_lt⟩)

theorem small_mono {N j q : ℕ} (h : j ≤ q) : smaller N j ∣ smaller N q := by
  apply Finset.lcm_dvd
  intro i hi
  obtain ⟨hi',hlt⟩ := mem_filter.mp hi
  exact Finset.dvd_lcm (f:=fun i => a (N/i)) (mem_filter.mpr ⟨hi',hlt.trans_le h⟩)

theorem last_coprime {N S k : ℕ} (hs : 0 < S) :
    (terminal N S k).Coprime (modulus N) := by
  have hm : 0 < modulus N := by
    apply Nat.pos_of_ne_zero
    apply Finset.lcm_ne_zero_iff.mpr
    exact fun i hi => (positive i (Nat.pos_of_mem_properDivisors hi)).ne'
  apply Nat.coprime_of_dvd
  intro r hr h₁ h₂
  have h : r ∣ last N S k := h₁.trans (Nat.gcd_dvd_right ..)
  exact (mem (Nat.mul_pos hs hm) (light_of_dvd hr h)).2.2.1 (dvd_mul_of_dvd_right h₂ _)

theorem past_coprime (N k j : ℕ) {S : ℕ} (hs : 0 < S) :
    (past N S k j).Coprime (smaller N (j+1)) := by
  apply Nat.Coprime.mul_left
  · exact (last_coprime hs).of_dvd_right (earlier_lcm ..)
  apply Nat.Coprime.prod_left
  intro q hq
  have h : smaller N (j+1) ∣ S*smaller N q :=
    dvd_mul_of_dvd_right (small_mono (mem_filter.mp hq).2) _
  exact ((avoids (N:=N) (q:=q) (k:=k) hs).of_dvd_right h).of_dvd_left (Nat.gcd_dvd_right ..)

theorem past_dvd (k j : ℕ) {N S : ℕ} (hn : 3 ≤ N) (hs : 0 < S) :
    past N S k j ∣ a N / smaller N (j+1) := by
  have hm : modulus N ∣ a N := by rw [recurrence N hn]; exact dvd_mul_left ..
  have he := (earlier_lcm N j).trans hm
  have hd : past N S k j ∣ a N := by
    apply dvd_trans _ (mass_self _ S k)
    rw [split_at N S k j hn hs]
    exact dvd_mul_left ..
  exact (Nat.dvd_div_iff_mul_dvd he).mpr
    ((past_coprime N k j hs).symm.mul_dvd_of_dvd_of_dvd he hd)

theorem half_dvd (k : ℕ) {N S : ℕ} (hn : 3 ≤ N) (hs : 0 < S) (he : 2 ∣ N) :
    past N S k 2 ∣ a N / a (N/2) := by
  have h₂ : 2 ∈ N.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_two,he,by omega⟩
  have hd : a (N/2) ∣ smaller N (2+1) :=
    Finset.dvd_lcm (f:=fun i => a (N/i)) (mem_filter.mpr ⟨h₂,by decide⟩)
  have hm : modulus N ∣ a N := by rw [recurrence N hn]; exact dvd_mul_left ..
  have he' := (earlier_lcm N 2).trans hm
  apply (Nat.dvd_div_iff_mul_dvd (hd.trans he')).mpr
  exact (Nat.mul_dvd_mul hd dvd_rfl).trans
    ((Nat.dvd_div_iff_mul_dvd he').mp (past_dvd k 2 hn hs))

end A211384LowMass
