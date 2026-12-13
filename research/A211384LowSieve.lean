import A211384LowTrichotomy

/-!
# Constraining the prime quotients which can contribute new factors

For q|N prime, a prime r assigned to q divides a(N/q), yet misses all
a(N/j) for smaller primes j|N. Consequently it enters at some d|N/q
whose complementary divisor N/d has no prime smaller than q. The
largest prime divisor of N, if simple, can enter only at d=N/q.
-/

namespace A211384LowMass
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1
open A211384Prefix A211384Research Finset

set_option maxHeartbeats 1600000

def possible (N q : ℕ) :=
  (N/q).divisors.filter (fun d => 3 ≤ d ∧ ∀ j ∈ N.primeFactors, j < q → ¬d ∣ N/j)

theorem avoids {N S q k : ℕ} (hs : 0 < S) :
    (part N S k q).Coprime (S*smaller N q) := by
  apply Nat.coprime_of_dvd
  intro r hr hd
  exact (mem (Nat.mul_pos hs (smaller_pos N q)) (light_of_dvd hr hd)).2.2.1

theorem hit_earlier {N S q k j : ℕ} (hs : 0 < S) (hj : j ∈ N.primeFactors)
    (hlt : j < q) : (part N S k q).Coprime (a (N/j)) := by
  apply Nat.Coprime.of_dvd_right _ (avoids hs)
  apply dvd_mul_of_dvd_right
  exact Finset.dvd_lcm (f:=fun i => a (N/i)) (mem_filter.mpr ⟨hj,hlt⟩)

theorem first_at {N S q k r : ℕ} (hs : 0 < S) (h₂ : a 2 ∣ S)
    (hq : q ∈ N.primeFactors)
    (hr : r.Prime) (hd : r ∣ part N S k q) :
    ∃ d ∈ possible N q, r ∣ round d ∧ ¬r ∣ before (N/q) d := by
  have hn := quot_pos hq
  have h₁ := hd.trans (mass_self _ _ _)
  have hnot : ¬r ∣ S := fun h =>
    hr.ne_one (((avoids hs).of_dvd_left hd).eq_one_of_dvd (dvd_mul_of_dvd_left h _))
  let s := (N/q).divisors.filter (fun i => r ∣ a i)
  have hs' : s.Nonempty :=
    ⟨N/q,mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨dvd_refl _,hn.ne'⟩,h₁⟩⟩
  obtain ⟨d,hmem,hmin⟩ := Finset.exists_min_image s id hs'
  obtain ⟨hd',hdv⟩ := mem_filter.mp hmem
  have hpos := Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp hd').1 hn
  have h₃ : 3 ≤ d := by
    by_contra! hl
    have h : d ∣ 2 := by
      obtain rfl|rfl : d=1 ∨ d=2 := by omega
      · exact one_dvd _
      exact dvd_refl _
    exact hnot ((hdv.trans (term_dvd h)).trans h₂)
  have hno : ∀ j ∈ N.primeFactors, j < q → ¬d ∣ N/j := by
    intro j hj hlt h
    exact hr.ne_one (((hit_earlier hs hj hlt).of_dvd_left hd).eq_one_of_dvd
      (hdv.trans (term_dvd h)))
  have hne : ¬r ∣ before (N/q) d := by
    intro h
    obtain ⟨j,hj,hdiv⟩ := of_lcm hr h
    obtain ⟨h₀,h₁⟩ := mem_filter.mp hj
    exact h₁.not_ge (hmin j (mem_filter.mpr ⟨h₀,hdiv⟩))
  refine ⟨d,mem_filter.mpr ⟨hd',h₃,hno⟩,?_,hne⟩
  rw [recurrence d h₃] at hdv
  exact (hr.dvd_mul.mp hdv).resolve_right (fun h => hne (h.trans (earlier hd')))

theorem sieve {N S q k : ℕ} (hs : 0 < S) (h₂ : a 2 ∣ S) (hq : q ∈ N.primeFactors) :
    part N S k q ∣ ∏ d ∈ possible N q,
      mass (round d) (S*smaller N q*before (N/q) d) k := by
  apply mass_dvd
  intro r hr
  obtain ⟨hr',_,ho,hk⟩ := mem (Nat.mul_pos hs (smaller_pos N q)) hr
  have hd : r ∣ part N S k q := dvd_prod_of_mem (fun i => i) hr
  obtain ⟨d,hd',hm,hn⟩ := first_at hs h₂ hq hr' hd
  have hdv := (Nat.mem_divisors.mp (mem_filter.mp hd').1).1
  have h₃ := (mem_filter.mp hd').2.1
  have h : r ∣ mass (round d) (S*smaller N q*before (N/q) d) k :=
    inherit (positive _ (quot_pos hq)) ((round_dvd h₃).trans (term_dvd hdv)) hr' hm
      (fun h => hn ((hr'.dvd_mul.mp h).resolve_left ho)) hk
  exact h.trans (dvd_prod_of_mem (fun j => mass (round j)
    (S*smaller N q*before (N/q) j) k) hd')

theorem largest {N q d : ℕ} (hq : q ∈ N.primeFactors)
    (hmax : ∀ j ∈ N.primeFactors, j ≤ q)
    (hsq : ¬q^2 ∣ N) (hd : d ∈ possible N q) : d = N/q := by
  obtain ⟨hd',_,hno⟩ := mem_filter.mp hd
  obtain ⟨hp,hdiv,hn⟩ := Nat.mem_primeFactors.mp hq
  obtain ⟨m,hm⟩ := (Nat.mem_divisors.mp hd').1
  by_contra hne
  obtain ⟨j,hj,hjm⟩ := Nat.exists_prime_and_dvd (show m ≠ 1 by
    intro h
    rw [h,mul_one] at hm
    exact hne hm.symm)
  have h₀ : j*d ∣ N/q := by rw [hm,mul_comm j]; exact Nat.mul_dvd_mul dvd_rfl hjm
  have h₁ := (Nat.dvd_div_iff_mul_dvd hdiv).mp h₀
  have hjn : j ∣ N := (dvd_mul_of_dvd_right (dvd_mul_right ..) _).trans h₁
  have hj' : j ∈ N.primeFactors := Nat.mem_primeFactors.mpr ⟨hj,hjn,hn⟩
  have hneq : j ≠ q := by
    rintro rfl
    rw [← mul_assoc] at h₁
    exact hsq (by rw [sq]; exact (dvd_mul_right ..).trans h₁)
  apply hno j hj' (lt_of_le_of_ne (hmax j hj') hneq)
  exact (Nat.dvd_div_iff_mul_dvd hjn).mpr (h₀.trans (Nat.div_dvd_of_dvd hdiv))

theorem largest_inactive {N S q k : ℕ} (hs : 0 < S) (h₂ : a 2 ∣ S)
    (hq : q ∈ N.primeFactors) (hmax : ∀ j ∈ N.primeFactors, j ≤ q)
    (hsq : ¬q^2 ∣ N) (hm : a (N/q-1) < modulus (N/q)) :
    q ∉ active N S k := by
  intro h
  have hh := (mem_filter.mp h).2
  obtain ⟨r,hr,hd⟩ := Nat.exists_prime_and_dvd hh.ne'
  obtain ⟨d,hd',hdv,_⟩ := first_at hs h₂ hq hr (hd.trans (Nat.gcd_dvd_right ..))
  rw [largest hq hmax hsq hd',round,Nat.div_eq_of_lt hm] at hdv
  exact hr.not_dvd_one hdv

end A211384LowMass
