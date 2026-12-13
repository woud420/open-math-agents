import A211384LowMass

/-!
# The rounding multiplier and maximal proper divisors

Write N=p²−1. A low-multiplicity prime in the predecessor either enters
at N itself or divides a(N/q) for a prime q|N. Charge it to the least
such q to avoid overlaps. The corresponding contributions are pairwise
coprime, and a dominant final modulus removes the terminal contribution.
-/

namespace A211384LowMass
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1
open A211384Prefix A211384Research Finset

set_option maxHeartbeats 1300000

def smaller (N q : ℕ) :=
  (N.primeFactors.filter (· < q)).lcm (fun d => a (N/d))

def part (N S k q : ℕ) :=
  mass (a (N/q)) (S * smaller N q) k

def last (N S k : ℕ) :=
  mass (round N) (S * modulus N) k

def earlierProduct (N S k : ℕ) :=
  ∏ q ∈ N.primeFactors, part N S k q

private theorem hit {r N : ℕ} (hr : r.Prime) (hd : r ∣ modulus N) (hn : 0 < N) :
    ∃ q ∈ N.primeFactors, r ∣ a (N/q) := by
  obtain ⟨d,hd',hdiv⟩ := of_lcm hr hd
  obtain ⟨⟨m,hm⟩,hlt⟩ := Nat.mem_properDivisors.mp hd'
  obtain ⟨q,hq,hqm⟩ := Nat.exists_prime_and_dvd (show m ≠ 1 by
    intro he
    rw [he,mul_one] at hm
    omega)
  have hqn : q ∣ N := by rw [hm]; exact dvd_mul_of_dvd_right hqm _
  refine ⟨q,Nat.mem_primeFactors.mpr ⟨hq,hqn,hn.ne'⟩,hdiv.trans (term_dvd ?_)⟩
  rw [Nat.dvd_div_iff_mul_dvd hqn,mul_comm,hm]
  exact Nat.mul_dvd_mul dvd_rfl hqm

private theorem small_lcm {r N q : ℕ} (hr : r.Prime) (h : r ∣ smaller N q) :
    ∃ j ∈ N.primeFactors, j < q ∧ r ∣ a (N/j) := by
  let s := N.primeFactors.filter (· < q)
  have hd : smaller N q ∣ (s.image (fun d => N/d)).lcm a := by
    apply Finset.lcm_dvd
    intro i hi
    exact Finset.dvd_lcm (Finset.mem_image.mpr ⟨i,hi,rfl⟩)
  obtain ⟨m,hm,hdm⟩ := of_lcm hr (h.trans hd)
  obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hm
  exact ⟨i,(mem_filter.mp hi).1,(mem_filter.mp hi).2,hdm⟩

theorem maximal {r N T S k : ℕ} (hn : 3 ≤ N) (ht : 0 < T)
    (hd : a N ∣ T) (hr : r.Prime) (hv : r ∣ a N)
    (ho : ¬r ∣ S) (hk : T.factorization r ≤ k) :
    r ∣ last N S k * earlierProduct N S k := by
  by_cases h : r ∣ modulus N
  · obtain ⟨q,hq,hq'⟩ := hit hr h (by omega)
    let s := N.primeFactors.filter (fun i => r ∣ a (N/i))
    have hs : s.Nonempty := ⟨q,mem_filter.mpr ⟨hq,hq'⟩⟩
    obtain ⟨j,hj,hmin⟩ := Finset.exists_min_image s id hs
    obtain ⟨hj',hj''⟩ := mem_filter.mp hj
    have hno : ¬r ∣ smaller N j := by
      intro h₀
      obtain ⟨i,hi,hlt,hdiv⟩ := small_lcm hr h₀
      exact hlt.not_ge (hmin i (mem_filter.mpr ⟨hi,hdiv⟩))
    have hpart : r ∣ part N S k j := by
      apply inherit ht ((term_dvd (Nat.div_dvd_of_dvd
        (Nat.dvd_of_mem_primeFactors hj'))).trans hd) hr hj'' _ hk
      exact fun hh => hno ((hr.dvd_mul.mp hh).resolve_left ho)
    exact dvd_mul_of_dvd_right (hpart.trans (dvd_prod_of_mem (part N S k) hj')) _
  have hround : r ∣ round N := by
    rw [recurrence N hn] at hv
    exact (hr.dvd_mul.mp hv).resolve_right h
  have ht' : r ∣ last N S k := inherit ht ((round_dvd hn).trans hd) hr hround
    (fun hh => h ((hr.dvd_mul.mp hh).resolve_left ho)) hk
  exact dvd_mul_of_dvd_left ht' _

theorem maximal_dvd {p U k : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p)
    (ha : a (p^2) = a p*U) :
    let N := p^2-1
    let S := a p*a (p-1)
    mass (a (p^2)*a N) S k ∣
      mass U S k * (last N S k * earlierProduct N S k) := by
  intro N S
  have hx := positive p hp.pos
  have hy := positive (p-1) (by omega)
  have hp₂ : 9 ≤ p^2 := by nlinarith
  have hn : 3 ≤ N := by unfold N; omega
  have hpos := Nat.mul_pos (positive (p^2) (by omega)) (positive N (by omega))
  apply mass_dvd
  intro r hr
  obtain ⟨hr',hd,ho,hk⟩ := mem (Nat.mul_pos hx hy) hr
  rcases hr'.dvd_mul.mp hd with h|h
  · have hu : r ∣ U := by
      rw [ha] at h
      exact (hr'.dvd_mul.mp h).resolve_left (fun h' => ho (dvd_mul_of_dvd_left h' _))
    have hd' : U ∣ a (p^2)*a N := by rw [ha]; exact dvd_mul_of_dvd_left (dvd_mul_left ..) _
    exact dvd_mul_of_dvd_left (inherit hpos hd' hr' hu ho hk) _
  exact dvd_mul_of_dvd_right (maximal hn hpos (dvd_mul_left ..) hr' h ho hk) _

theorem large {p U k : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p)
    (ha : a (p^2) = a p*U)
    (h : a (p^2) < mass (a (p^2)*a (p^2-1)) (a p*a (p-1)) k ^ 100) :
    let N := p^2-1
    let S := a p*a (p-1)
    a (p^2) < (mass U S k * (last N S k * earlierProduct N S k))^100 := by
  intro N S
  have he : 0 < earlierProduct N S k := prod_pos (fun _ _ => mass_pos _ _ _)
  exact h.trans_le (Nat.pow_le_pow_left (Nat.le_of_dvd
    (Nat.mul_pos (mass_pos _ _ _) (Nat.mul_pos (mass_pos _ _ _) he))
    (maximal_dvd hp hp3 ha)) _)

theorem dominant {N S k : ℕ} (hm : a (N-1) < modulus N) :
    last N S k = 1 := by
  have h := mass_self (round N) (S*modulus N) k
  have hr : round N = 1 := by rw [round,Nat.div_eq_of_lt hm]
  exact Nat.eq_one_of_dvd_one (h.trans (by rw [hr]))


theorem light_of_dvd {r T S k : ℕ} (h : r.Prime) (hd : r ∣ mass T S k) :
    r ∈ light T S k := by
  have hm := Nat.mem_primeFactors.mpr ⟨h,hd,(mass_pos _ _ _).ne'⟩
  unfold mass at hm
  rw [Nat.primeFactors_prod (s:=light T S k) (fun _ h =>
    Nat.prime_of_mem_primeFactors (mem_sdiff.mp (mem_filter.mp h).1).1)] at hm
  exact hm

theorem quot_pos {N q : ℕ} (hq : q ∈ N.primeFactors) : 0 < N/q := by
  obtain ⟨_,hd,hn⟩ := Nat.mem_primeFactors.mp hq
  exact Nat.pos_of_dvd_of_pos (Nat.div_dvd_of_dvd hd) (by omega)

theorem smaller_pos (N q : ℕ) : 0 < smaller N q := by
  apply Nat.pos_of_ne_zero
  apply Finset.lcm_ne_zero_iff.mpr
  intro i hi
  exact (positive _ (quot_pos (mem_filter.mp hi).1)).ne'

theorem coprime_parts {N S q j k : ℕ} (hs : 0 < S) (hq : q ∈ N.primeFactors)
    (hlt : q < j) : (part N S k q).Coprime (part N S k j) := by
  apply Nat.coprime_of_dvd
  intro r hr h₁ h₂
  have hn := (mem (Nat.mul_pos hs (smaller_pos N j)) (light_of_dvd hr h₂)).2.2.1
  have hd : a (N/q) ∣ smaller N j :=
    Finset.dvd_lcm (f:=fun i => a (N/i)) (mem_filter.mpr ⟨hq,hlt⟩)
  exact hn (dvd_mul_of_dvd_right ((h₁.trans (mass_self _ _ _)).trans hd) _)

theorem part_dvd {N S q k : ℕ} (hq : q ∈ N.primeFactors) :
    part N S k q ∣ modulus N := by
  obtain ⟨hp,hd,hn⟩ := Nat.mem_primeFactors.mp hq
  apply dvd_trans (mass_self _ _ _)
  exact Finset.dvd_lcm (Nat.mem_properDivisors.mpr
    ⟨Nat.div_dvd_of_dvd hd,Nat.div_lt_self (by omega) hp.one_lt⟩)

theorem coprime_last {N S q k : ℕ} (hs : 0 < S) (hq : q ∈ N.primeFactors) :
    (last N S k).Coprime (part N S k q) := by
  have hm : 0 < modulus N := by
    apply Nat.pos_of_ne_zero
    apply Finset.lcm_ne_zero_iff.mpr
    exact fun i hi => (positive i (Nat.pos_of_mem_properDivisors hi)).ne'
  apply Nat.coprime_of_dvd
  intro r hr h₁ h₂
  have hn := (mem (Nat.mul_pos hs hm) (light_of_dvd hr h₁)).2.2.1
  exact hn (dvd_mul_of_dvd_right (h₂.trans (part_dvd hq)) _)

end A211384LowMass
