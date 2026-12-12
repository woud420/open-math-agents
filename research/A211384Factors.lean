import A211384BaseFilter

/-!
# The prime factors of (p-1)/2 for two families of exponents in A211384

The earlier terms at d and 2d exclude each odd prime d from 7 to 25000
for all p when the exponent is a prime power. For exponents supported
on 2 and 3, the small part of the halfway index belongs to {1,5,7,61}.
-/

namespace A211384Base
set_option maxRecDepth 8000
set_option maxHeartbeats 1000000

open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384Fifty

/-- A small prime divisor forces a prime factor of j outside the
common divisors of the two differences. Both differences are divisible
by 2 and 3, so this new factor is at least 5. -/
theorem factor {p d j : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p)
    (hd : d.Prime) (hd7 : 7 ≤ d) (hu : d ≤ 25000) (hdp' : d ∣ p-1)
    (h7 : d ≠ 7) (h61 : d ≠ 61) (he : a p = 4^j) :
    ∃ r : ℕ, r.Prime ∧ 5 ≤ r ∧ r ∣ j ∧ ¬ r ∣ Nat.gcd (a d-1) (a (2*d)-3) := by
  obtain ⟨u,hu'⟩ := hp.odd_of_ne_two (by omega)
  have hdp : 2*d ∣ p-1 :=
    ((hd.odd_of_ne_two (by omega)).coprime_two_left).mul_dvd_of_dvd_of_dvd (by omega) hdp'
  have hj : 0 < j := by
    have h : p ≤ a p := A211384Prefix.increasing.id_le p
    by_contra! ht
    rw [show j = 0 by omega,pow_zero] at he
    omega
  have h2 : ¬ 2 ∣ a (2*d) := by
    intro hh
    have := hh.trans (term_dvd hdp)
    have h4 : 2 ∣ 4^j := (by decide : 2 ∣ 4).trans (dvd_pow_self _ hj.ne')
    rw [← he,OMA.A211384.prime_increment p hp3 hp] at h4
    omega
  have h2d : ¬ 2 ∣ a d := fun h => h2 (h.trans (term_dvd (dvd_mul_left d 2)))
  have h3d := (show 3 ∣ a 2 by decide).trans (term_dvd (dvd_mul_right 2 d))
  obtain ⟨w,hw⟩ := hd.odd_of_ne_two (by omega)
  have h3' := (show 3 ∣ a 2 by decide).trans (term_dvd (show 2 ∣ d-1 by omega))
  have ha := OMA.A211384.prime_increment d (by omega) hd
  have hx : 1 < a (2*d) := lt_of_lt_of_le (by omega : 1 < 2*d)
    (A211384Prefix.increasing.id_le _)
  have hmax : a 50000 ≤ 2^207 := by rw [← exact_lookup _ (by decide) le_rfl]; decide +kernel
  have hux := (A211384Prefix.increasing.monotone (by omega : 2*d ≤ 50000)).trans hmax
  have ho := A211384Research.order_constraint hp hp3 hdp he
  have htest := checked hd7 hu (hd.odd_of_ne_two (by omega)) h2 (by omega) h7 h61
  obtain ⟨r,hr,hrd,hrg⟩ := outside hx hux (Nat.pos_of_dvd_of_pos ho hj) htest
  refine ⟨r,hr,?_,hrd.trans ho,hrg⟩
  have h6 : 6 ∣ Nat.gcd (a d-1) (a (2*d)-3) := Nat.dvd_gcd (by omega) (by omega)
  have hr6 : ¬ r ∣ 6 := fun h => hrg (h.trans h6)
  have hr2 := hr.two_le
  by_contra! h
  interval_cases r <;> revert hr hr6 <;> decide

theorem exceptions {p d j : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p)
    (hd : d = 7 ∨ d = 61) (hdp : d ∣ p-1) (he : a p = 4^j) : 6 ∣ j := by
  obtain ⟨u,hu⟩ := hp.odd_of_ne_two (by omega)
  rcases hd with rfl|rfl
  · have hx : 13 ∣ a 14 := by rw [← exact_lookup _ (by decide) (by decide)]; decide +kernel
    exact A211384PrimeExponent.period hp hp3 (by omega : 14 ∣ p-1) hx
      (by decide) (by decide) (by decide) he
  · have hx : 37 ∣ a 122 := by rw [← exact_lookup _ (by decide) (by decide)]; decide +kernel
    have ht : 18 ∣ j := A211384PrimeExponent.period hp hp3 (by omega : 122 ∣ p-1) hx
      (by decide) (by decide) (by decide +kernel) he
    exact (by decide : 6 ∣ 18).trans ht

/-- No odd prime from 7 through 25000 can divide p-1. This
restriction applies to arbitrarily large p and prime-power exponents. -/
theorem gap {p d j : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p) (hd : d.Prime)
    (hd7 : 7 ≤ d) (hdp : d ∣ p-1) (hj : IsPrimePow j) (he : a p = 4^j) :
    25000 < d := by
  by_contra! hu
  obtain ⟨r,k,hr,_,rfl⟩ := (isPrimePow_nat_iff _).mp hj
  by_cases h : d = 7 ∨ d = 61
  · have ht := exceptions hp hp3 h hdp he
    have h2 := Nat.prime_two.dvd_of_dvd_pow ((by decide : 2 ∣ 6).trans ht)
    have h3 := Nat.prime_three.dvd_of_dvd_pow ((by decide : 3 ∣ 6).trans ht)
    rcases (Nat.dvd_prime hr).mp h2 with h|h <;> omega
  obtain ⟨s,hs,_,hsd,hg⟩ := factor hp hp3 hd hd7 hu hdp (fun e => h (.inl e)) (fun e => h (.inr e)) he
  have hsr := ((Nat.dvd_prime hr).mp (hs.dvd_of_dvd_pow hsd)).resolve_left hs.ne_one
  subst s
  obtain ⟨u,hu'⟩ := hp.odd_of_ne_two (by omega)
  have hd2 : 2*d ∣ p-1 :=
    ((hd.odd_of_ne_two (by omega)).coprime_two_left).mul_dvd_of_dvd_of_dvd (by omega) hdp
  exact hg (base_dvd hp hp3 hd (by omega) hd2 hr he)

/-- The exceptional factor 5 occurs at most once, forcing a power of 3
as exponent. Divisibility by 25 would force the even term at 50. -/
theorem five {p j : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p) (h5 : 5 ∣ p-1)
    (hj : IsPrimePow j) (he : a p = 4^j) :
    ¬ 25 ∣ p-1 ∧ ∃ k : ℕ, 0 < k ∧ j = 3^k := by
  obtain ⟨r,k,hr,hk,rfl⟩ := (isPrimePow_nat_iff _).mp hj
  obtain ⟨u,hu⟩ := hp.odd_of_ne_two (by omega)
  constructor
  · intro h25
    have hx : 2 ∣ a 50 := by rw [← exact_lookup _ (by decide) (by decide)]; decide +kernel
    have hd := hx.trans (term_dvd (by omega : 50 ∣ p-1))
    have h4 := (by decide : 2 ∣ 4).trans (dvd_pow_self 4 (pow_pos hr.pos k).ne')
    rw [← he,OMA.A211384.prime_increment p hp3 hp] at h4
    omega
  · have hx : 7 ∣ a 5 := by decide
    have ht : 3 ∣ r^k := A211384PrimeExponent.period hp hp3 h5 hx
      (by decide) (by decide) (by decide) he
    have h := ((Nat.dvd_prime hr).mp (Nat.prime_three.dvd_of_dvd_pow ht)).resolve_left (by decide)
    exact ⟨k,hk,by rw [h]⟩

/-- After removing a possible factor of five, the halfway index is
either a large prime or at least the square of the cutoff. -/
theorem rough {p j : ℕ} (hp : p.Prime) (hr : p%12 = 11)
    (hj : IsPrimePow j) (he : a p = 4^j) :
    ∃ m : ℕ, 1 < m ∧ 25000 < m.minFac ∧ (m.Prime ∨ 25001^2 ≤ m) ∧
      (p = 2*m+1 ∨ (p = 10*m+1 ∧ ∃ k : ℕ, 0 < k ∧ j = 3^k)) := by
  have hbig := A211384Extension.prime_lower hp hr he
  obtain ⟨m,hm,h5,hs⟩ : ∃ m : ℕ, 1 < m ∧ ¬ 5 ∣ m ∧
      (p = 2*m+1 ∨ (p = 10*m+1 ∧ ∃ k : ℕ, 0 < k ∧ j = 3^k)) := by
    by_cases h5 : 5 ∣ p-1
    · obtain ⟨h25,hk⟩ := five hp (by omega) h5 hj he
      exact ⟨(p-1)/10,by omega,by omega,Or.inr ⟨by omega,hk⟩⟩
    · exact ⟨(p-1)/2,by omega,by omega,Or.inl (by omega)⟩
  have hq := Nat.minFac_prime hm.ne'
  have hd := Nat.minFac_dvd m
  have hm' : m ∣ p-1 := by
    rcases hs with h|⟨h,_⟩
    · exact ⟨2,by omega⟩
    · exact ⟨10,by omega⟩
  have h2 : ¬ 2 ∣ m := by rcases hs with h|⟨h,_⟩ <;> omega
  have h3 : ¬ 3 ∣ m := fun h => (show ¬ 3 ∣ p-1 by omega) (h.trans hm')
  have hq2 : m.minFac ≠ 2 := by intro h; rw [h] at hd; exact h2 hd
  have hq3 : m.minFac ≠ 3 := by intro h; rw [h] at hd; exact h3 hd
  have hq5 : m.minFac ≠ 5 := by intro h; rw [h] at hd; exact h5 hd
  have h7 : 7 ≤ m.minFac := by
    obtain ⟨s,hs'⟩ := hq.odd_of_ne_two hq2
    have := hq.two_le
    omega
  have hl := gap hp (by omega) hq h7 (hd.trans hm') hj he
  refine ⟨m,hm,hl,?_,hs⟩
  by_cases hpm : m.Prime
  · exact Or.inl hpm
  · exact Or.inr ((Nat.pow_le_pow_left hl 2).trans (Nat.minFac_sq_le_self (by omega) hpm))

/-- Among 5, 7, 61 at most one factor, counted with multiplicity,
can occur unless 5 divides j. The one possible odd term at twice a
product is a(70), and its divisor 25 requires 10 to divide j. -/
theorem pair {p j x y : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p) (he : a p = 4^j)
    (hx : x = 5 ∨ x = 7 ∨ x = 61) (hy : y = 5 ∨ y = 7 ∨ y = 61)
    (hd : x*y ∣ (p-1)/2) : 5 ∣ j := by
  have hh : 2*(x*y) ∣ p-1 := by
    obtain ⟨u,hu⟩ := hp.odd_of_ne_two (by omega)
    have h := Nat.mul_dvd_mul_left 2 hd
    rwa [show 2*((p-1)/2) = p-1 by omega] at h
  by_cases h : x*y = 35
  · rw [h] at hh
    have ht : 25 ∣ a (2*35) := by rw [← exact_lookup _ (by decide) (by decide)]; decide +kernel
    have hj : 10 ∣ j := A211384PrimeExponent.period hp hp3 hh ht
      (by decide) (by decide) (by decide +kernel) he
    exact (by decide : 5 ∣ 10).trans hj
  have heven : 2 ∣ a (2*(x*y)) := by
    rcases hx with rfl|rfl|rfl <;> rcases hy with rfl|rfl|rfl <;>
      first | exact (h (by decide)).elim
            | rw [← exact_lookup _ (by decide) (by decide)]; decide +kernel
  have hj : j ≠ 0 := by
    have : p ≤ a p := A211384Prefix.increasing.id_le p
    rintro rfl
    rw [pow_zero] at he
    omega
  have h2 := heven.trans (term_dvd hh)
  have h4 : 2 ∣ 4^j := (by decide : 2 ∣ 4).trans (dvd_pow_self _ hj)
  rw [← he,OMA.A211384.prime_increment p hp3 hp] at h4
  omega

private theorem small {p j d : ℕ} (hp : p.Prime) (hr : p%12 = 11)
    (he : a p = 4^j) (hs : ∀ q : ℕ, q.Prime → q ∣ j → q ≤ 3)
    (hd : d.Prime) (hdp : d ∣ (p-1)/2) (hu : d ≤ 25000) :
    d = 5 ∨ d = 7 ∨ d = 61 := by
  have h2 : d ≠ 2 := by intro h; rw [h] at hdp; omega
  have h3 : d ≠ 3 := by intro h; rw [h] at hdp; omega
  obtain ⟨i,hi⟩ := hd.odd_of_ne_two h2
  have := hd.two_le
  by_contra! h
  have hd' : d ∣ p-1 := hdp.trans ⟨2,by omega⟩
  obtain ⟨r,hr',h5,hj,_⟩ := factor hp (by omega) hd (by omega) hu hd' h.2.1 h.2.2 he
  have := hs r hr' hj
  omega

/-- For any exponent supported on 2 and 3, the entire small part of
the halfway index is 1, 5, 7 or 61. The remaining factor is prime or
at least 25001 squared. -/
theorem smooth {p j : ℕ} (hp : p.Prime) (hr : p%12 = 11)
    (he : a p = 4^j) (hs : ∀ q : ℕ, q.Prime → q ∣ j → q ≤ 3) :
    ∃ t m : ℕ, (t = 1 ∨ t = 5 ∨ t = 7 ∨ t = 61) ∧ (p-1)/2 = t*m ∧
      1 < m ∧ 25000 < m.minFac ∧ (m.Prime ∨ 25001^2 ≤ m) := by
  let b := (p-1)/2
  have hb : 61 < b := by
    have := A211384Extension.prime_lower hp hr he
    unfold b
    omega
  have hsplit : ∃ t m : ℕ, (t = 1 ∨ t = 5 ∨ t = 7 ∨ t = 61) ∧ b = t*m ∧
      1 < m ∧ 25000 < m.minFac := by
    by_cases h : 25000 < b.minFac
    · exact ⟨1,b,Or.inl rfl,(one_mul _).symm,by omega,h⟩
    have hq := Nat.minFac_prime (show b ≠ 1 by omega)
    have hd := Nat.minFac_dvd b
    have hq' := small hp hr he hs hq hd (by omega)
    obtain ⟨m,hm⟩ := hd
    have hm1 : 1 < m := by
      by_contra! hm'
      have := Nat.mul_le_mul_left b.minFac hm'
      omega
    refine ⟨b.minFac,m,Or.inr hq',hm,hm1,?_⟩
    by_contra! hl
    have hq2 := Nat.minFac_prime hm1.ne'
    have hd2 := Nat.minFac_dvd m
    have hm' : m ∣ b := ⟨b.minFac,hm.trans (mul_comm ..)⟩
    have hq2' := small hp hr he hs hq2 (hd2.trans hm') hl
    have ht : b.minFac*m.minFac ∣ b := (Nat.mul_dvd_mul_left b.minFac hd2).trans
      (dvd_of_eq hm.symm)
    have h5 := pair hp (by omega) he hq' hq2' ht
    exact (by decide : ¬ 5 ≤ 3) (hs 5 (by decide) h5)
  obtain ⟨t,m,ht,hm,hm1,hl⟩ := hsplit
  refine ⟨t,m,ht,hm,hm1,hl,?_⟩
  by_cases hpm : m.Prime
  · exact Or.inl hpm
  · exact Or.inr ((Nat.pow_le_pow_left hl 2).trans (Nat.minFac_sq_le_self (by omega) hpm))

/-- Below the square threshold, fixing the small part leaves only a
prime cofactor. This statement covers the union of the two exponent
families and keeps the additional restrictions on each small part. -/
theorem below {p j : ℕ} (hp : p.Prime) (hr : p%12 = 11)
    (he : a p = 4^j) (hb : p < 1250100003)
    (hj : IsPrimePow j ∨ ∀ q : ℕ, q.Prime → q ∣ j → q ≤ 3) :
    ∃ q : ℕ, q.Prime ∧ 25000 < q ∧
      (p = 2*q+1 ∨ (p = 10*q+1 ∧ 3 ∣ j) ∨
        (p = 14*q+1 ∧ 6 ∣ j) ∨ (p = 122*q+1 ∧ 6 ∣ j)) := by
  have h5 (h : 5 ∣ p-1) : 3 ∣ j := A211384PrimeExponent.period hp (by omega)
    h (by decide : 7 ∣ a 5) (by decide) (by decide) (by decide) he
  rcases hj with h|h
  · obtain ⟨q,hq,hmin,hpr,hp'⟩ := rough hp hr h he
    have hpr' : q.Prime := hpr.resolve_right (by rcases hp' with h|⟨h,_⟩ <;> omega)
    rw [hpr'.minFac_eq] at hmin
    refine ⟨q,hpr',hmin,?_⟩
    rcases hp' with heq|⟨heq,_⟩
    · exact Or.inl heq
    · exact Or.inr (Or.inl ⟨heq,h5 (by omega)⟩)
  · obtain ⟨t,q,ht,heq,hq,hmin,hpr⟩ := smooth hp hr he h
    have hle := Nat.le_mul_of_pos_left q (show 0 < t by omega)
    have hpr' : q.Prime := hpr.resolve_right (by omega)
    rw [hpr'.minFac_eq] at hmin
    refine ⟨q,hpr',hmin,?_⟩
    rcases ht with rfl|rfl|rfl|rfl
    · exact Or.inl (by omega)
    · exact Or.inr (Or.inl ⟨by omega,h5 (by omega)⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨by omega,
        exceptions hp (by omega) (Or.inl rfl) (by omega : 7 ∣ p-1) he⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨by omega,
        exceptions hp (by omega) (Or.inr rfl) (by omega : 61 ∣ p-1) he⟩))

end A211384Base
