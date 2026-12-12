import A211384HalfMillion

/-!
# Excluding even prime powers at composite unit steps of A211384

In the case 3 ∤ n each prime divisor p has a(p) = 4^j and p ≡ 11 mod 12.
A product of two such primes is 1 mod 4, so an even unit step requires
at least three prime factors counted with multiplicity.
-/

namespace A211384Even
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384Research

private theorem prime_term {p n k : ℕ} (ho : ¬ 2 ∣ n) (h3 : ¬ 3 ∣ n)
    (he : a n = 2^k) (hp : p.Prime) (hd : p ∣ n) :
    p % 12 = 11 ∧ 500111 ≤ p ∧ ∃ j : ℕ, 323 ≤ j ∧ a p = 4^j := by
  have hp2 : ¬ 2 ∣ p := fun h => ho (h.trans hd)
  have hp3 : ¬ 3 ∣ p := fun h => h3 (h.trans hd)
  have hp5 : 5 ≤ p := by have := hp.two_le; omega
  have ha : a p ∣ 2^k := by rw [← he]; exact term_dvd hd
  obtain ⟨u,_,hu⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp ha
  have hu0 : u ≠ 0 := by
    have h : p ≤ a p := A211384Prefix.increasing.id_le p
    rintro rfl
    rw [pow_zero] at hu
    omega
  have hr := prime_with_even_term_mod_twelve hp hp5 (hu ▸ dvd_pow_self _ hu0)
  obtain ⟨j,hj⟩ := power_two_exponent_even (by omega) hp2
    (OMA.A211384.prime_increment p (by omega) hp) hu.symm
  have he' : a p = 4^j := by rw [hu,hj,pow_mul]; rfl
  exact ⟨hr,A211384Stream.prime_lower hp hr he',j,A211384Stream.floor hp hr he',he'⟩

theorem cube {n k : ℕ} (hn : 1 < n) (hc : ¬ n.Prime) (h3 : ¬ 3 ∣ n)
    (hu : a n = a (n-1)+1) (he : a n = 2^k) : 500111^3 ≤ n := by
  have hk : k ≠ 0 := by
    have h : n ≤ a n := A211384Prefix.increasing.id_le n
    rintro rfl
    rw [pow_zero] at he
    omega
  have ho : ¬ 2 ∣ n := by
    intro h
    have ht : 3 ∣ 2^k := by rw [← he]; exact (by decide : 3 ∣ a 2).trans (term_dvd h)
    exact (by decide : ¬ 3 ∣ 2) (Nat.prime_three.dvd_of_dvd_pow ht)
  have hn4 : ¬ 4 ∣ n-1 := by
    intro h
    have ht := (by decide : 2 ∣ a 4).trans (term_dvd h)
    have := dvd_pow_self 2 hk
    omega
  obtain ⟨p,hp,hd⟩ := Nat.exists_prime_and_dvd hn.ne'
  obtain ⟨hr,hb,_⟩ := prime_term ho h3 he hp hd
  obtain ⟨m,hm⟩ := hd
  have hm1 : 1 < m := by
    by_contra! h
    obtain rfl|rfl : m = 0 ∨ m = 1 := by omega
    · simp at hm; omega
    · rw [mul_one] at hm; exact hc (hm.symm ▸ hp)
  have hmd : m ∣ n := ⟨p,hm.trans (mul_comm ..)⟩
  have hmc : ¬ m.Prime := by
    intro h
    have hrm := (prime_term ho h3 he h hmd).1
    have h4 : n % 4 = 1 := by
      rw [hm,Nat.mul_mod,show p%4=3 by omega,show m%4=3 by omega]
    omega
  obtain ⟨_,hmin,_⟩ := prime_term ho h3 he (Nat.minFac_prime hm1.ne')
    ((Nat.minFac_dvd m).trans hmd)
  have hm2 := (Nat.pow_le_pow_left hmin 2).trans (Nat.minFac_sq_le_self (by omega) hmc)
  rw [hm,show (500111:ℕ)^3 = 500111 * 500111^2 by decide]
  exact Nat.mul_le_mul hb hm2

theorem lower {n : ℕ} (hn : 26 ≤ n) (hc : ¬ n.Prime)
    (hu : a n = a (n-1)+1) (h2 : 2 ∣ a n) (hp : IsPrimePow (a n)) : 750333036963 ≤ n := by
  have ho : ¬ 2 ∣ n := fun h => by have := A211384Prefix.even_index h hp; omega
  by_cases h3 : 3 ∣ n
  · exact A211384Research.index_lower (B:=500111)
      (fun _ hq hr hl _ he => hl.not_ge (A211384Stream.prime_lower hq hr he)) hn h3 ho hu hp
  obtain ⟨r,k,hr,_,he⟩ := (isPrimePow_nat_iff _).mp hp
  rw [← he] at h2
  have hr2 := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hr).mp (Nat.prime_two.dvd_of_dvd_pow h2)
  subst r
  exact (show 750333036963 ≤ 500111^3 by decide).trans (cube (by omega) hc h3 hu he.symm)

end A211384Even
