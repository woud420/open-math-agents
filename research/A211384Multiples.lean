import A211384Pairs

/-!
# Combining terms at exceptional prime factors in A211384

If p is an odd prime with a(p) even,  a(p−1) = a(p)−1 is odd.
For a(x) a power of two the two divisors a(x) and a(p)−1 of
a(x(p−1)) are coprime. This gives a multiplicative lower bound
on a(px), with a strict improvement at squares and triples.
-/

namespace A211384Multiples
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384Research
set_option maxHeartbeats 1000000
set_option maxRecDepth 5000

/-- The preceding product already contains two coprime factors. -/
theorem adjacent {p x r : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p)
    (he : 2 ∣ a p) (hx : a x = 2^r) :
    a x*a (p-1) ∣ a (x*(p-1)) := by
  have hodd : ¬ 2 ∣ a (p-1) := by
    rw [OMA.A211384.prime_increment p hp3 hp] at he
    omega
  have hc := (Nat.prime_two.coprime_iff_not_dvd.mpr hodd).pow_left r
  rw [← hx] at hc
  exact hc.mul_dvd_of_dvd_of_dvd (term_dvd (dvd_mul_right ..)) (term_dvd (dvd_mul_left ..))

/-- Whenever the left-hand factors are powers of two, adjoining another
exceptional prime multiplies the lower bound by its term. -/
theorem combine {p x r : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p)
    (he : 2 ∣ a p) (hx : a x = 2^r) (hx' : 0 < x) :
    a x*a p ≤ a (x*p) := by
  have hl := Nat.le_of_dvd (positive _ (Nat.mul_pos hx' (by omega))) (adjacent hp hp3 he hx)
  have h := A211384Prefix.increasing (Nat.mul_lt_mul_of_pos_left (show p-1 < p by omega) hx')
  obtain ⟨k,hk⟩ := term_dvd (show x ∣ x*p from dvd_mul_right ..)
  have hd := Nat.lt_of_mul_lt_mul_left (show a x*a (p-1) < a x*k by omega)
  rw [hk,OMA.A211384.prime_increment p hp3 hp]
  exact Nat.mul_le_mul_left _ hd

/-- If equality holds, the entire product interval has length a(x). -/
theorem tight {p x r : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p)
    (he : 2 ∣ a p) (hx : a x = 2^r) (hx' : 0 < x)
    (heq : a x*a p = a (x*p)) :
    a (x*(p-1)) = a x*a (p-1) := by
  have h := A211384Prefix.increasing (Nat.mul_lt_mul_of_pos_left (show p-1 < p by omega) hx')
  have hl := Nat.le_of_dvd (positive _ (Nat.mul_pos hx' (by omega))) (adjacent hp hp3 he hx)
  obtain ⟨k,hk⟩ := term_dvd (show x ∣ x*(p-1) from dvd_mul_right ..)
  have hd := Nat.lt_of_mul_lt_mul_left (show a x*k < a x*a p by omega)
  rw [OMA.A211384.prime_increment p hp3 hp] at hd
  exact le_antisymm (hk.le.trans (Nat.mul_le_mul_left _ (by omega))) hl


/-- At an exceptional square the Mersenne factor already contains at
least two full exponent periods of the smaller term. -/
theorem square {p t s : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p)
    (ht : 1 < t) (h : a p = 2^t) (hs : a (p^2) = 2^s) :
    ∃ r, 3 ≤ r ∧ r ≤ t ∧ 2*t+r ≤ s ∧ Nat.lcm t 18 ∣ s-r ∧
      a (p^2-1) = 2^r * (2^(s-r) - 1) := by
  obtain ⟨r,hr,hrt,hrs,hdiv,he⟩ := square_constraints hp hp5 ht h hs
  have h₁ : 2 ∣ a p := by rw [h]; exact dvd_pow_self _ (by omega)
  have h₂ := Nat.le_of_dvd (positive _ (Nat.mul_pos hp.pos (by omega)))
    (adjacent hp (by omega) h₁ h)
  have h₃ := A211384Prefix.increasing (show p*(p-1) < p^2-1 by
    rw [Nat.mul_sub,mul_one,sq]
    have : p ≤ p*p := Nat.le_mul_of_pos_right _ hp.pos
    omega)
  have hs' : t < s-r := by
    by_contra! hh
    have hb := Nat.pow_le_pow_right (by decide : 0 < 2) hh
    have hc := Nat.pow_le_pow_right (by decide : 0 < 2) hrt
    have hd := Nat.mul_le_mul hc (Nat.sub_le_sub_right hb 1)
    rw [← h,OMA.A211384.prime_increment p (by omega) hp,Nat.add_sub_cancel] at hd
    rw [← he,← OMA.A211384.prime_increment p (by omega) hp] at hd
    omega
  obtain ⟨k,hk⟩ := (Nat.dvd_lcm_left t 18).trans hdiv
  have hk' : 2 ≤ k := by
    by_contra! h
    have := Nat.mul_le_mul_left t (show k ≤ 1 by omega)
    rw [mul_one] at this
    omega
  have := Nat.mul_le_mul_right t hk'
  rw [mul_comm k] at this
  exact ⟨r,hr,hrt,by omega,hdiv,he⟩

/-- For x = 3 equality cannot occur. There is no multiple of six
strictly between 4a(p)−4 and 4a(p). -/
theorem triple {p t s : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p)
    (ha : a p = 2^t) (hs : a (3*p) = 2^s) :
    t+3 ≤ s := by
  have hp3 : 3 ≤ p := by omega
  have ht : 0 < t := by
    have h : p ≤ a p := A211384Prefix.increasing.id_le p
    by_contra! h0
    rw [show t=0 by omega,pow_zero] at ha
    omega
  have he : 2 ∣ a p := by rw [ha]; exact dvd_pow_self _ ht.ne'
  have hr := prime_with_even_term_mod_twelve hp hp5 he
  have hl := Nat.le_of_dvd (positive _ (Nat.mul_pos (by decide : 0 < 3) (by omega)))
    (adjacent hp hp3 he (show a 3 = 2^2 by decide))
  have h₁ := A211384Prefix.increasing (show 3*(p-1) < 3*p-1 by omega)
  have h₂ := A211384Prefix.increasing (show 3*p-1 < 3*p by omega)
  have hd := (show 6 ∣ a 4 by decide).trans (term_dvd (show 4 ∣ 3*p-1 by omega))
  have h3 := (show 3 ∣ a 2 by decide).trans (term_dvd (show 2 ∣ p-1 by omega))
  rw [show a 3=4 by decide] at hl
  have h : 2^(t+2) < 2^s := by
    rw [pow_add,← ha,← hs,show (2:ℕ)^2=4 by decide,OMA.A211384.prime_increment p hp3 hp]
    omega
  exact (Nat.pow_lt_pow_iff_right (by decide : 1 < (2:ℕ))).mp h


private theorem subterm {p n k : ℕ} (hn : a n=2^k) (hd : p ∣ n) : ∃ t, a p=2^t := by
  have ha := term_dvd hd
  rw [hn] at ha
  obtain ⟨t,_,ht⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp ha
  exact ⟨t,ht⟩

private theorem step {p x u : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) (hx : 0 < x)
    (ha : a (3*(p*x))=2^u) : a (3*x)*a p ≤ a (3*(p*x)) := by
  rw [show 3*(p*x)=3*x*p by ring] at ha ⊢
  obtain ⟨r,hr⟩ := subterm ha (dvd_mul_right ..)
  obtain ⟨t,ht⟩ := subterm ha (dvd_mul_left ..)
  have he : 2 ∣ a p := by
    rw [ht]
    apply dvd_pow_self
    intro hz
    have : p ≤ a p := A211384Prefix.increasing.id_le _
    rw [hz,pow_zero] at ht
    omega
  exact combine hp (by omega) he hr (by omega)

private theorem product_aux {l : List ℕ} {u : ℕ}
    (he : a (3*l.prod) = 2^u) (hl : ∀ p ∈ l, p.Prime ∧ 5 ≤ p)
    (hne : l ≠ []) :
    8*(l.map a).prod ≤ a (3*l.prod) := by
  induction l generalizing u with
  | nil => contradiction
  | cons p l ih =>
    have ⟨hp,hp5⟩ := hl p List.mem_cons_self
    rw [List.prod_cons] at he ⊢
    rw [List.map_cons,List.prod_cons]
    by_cases h : l = []
    · subst l
      rw [List.prod_nil,mul_one] at he
      simp only [List.map_nil,List.prod_nil,mul_one]
      obtain ⟨t,ht⟩ := subterm he (dvd_mul_left ..)
      have h₁ := Nat.pow_le_pow_right (by decide : 0 < 2) (triple hp hp5 ht he)
      rw [pow_add,← ht,← he] at h₁
      rw [mul_comm]
      exact h₁
    · have hsub : ∀ q ∈ l, q.Prime ∧ 5 ≤ q := fun q hq => hl q (List.mem_cons_of_mem _ hq)
      obtain ⟨r,hr⟩ := subterm he (show 3*l.prod ∣ 3*(p*l.prod) by
        rw [show 3*(p*l.prod)=(3*l.prod)*p by ring]
        exact dvd_mul_right ..)
      have h₁ := ih hr hsub h
      have hpos : 0 < l.prod := by
        apply List.prod_pos
        intro q hq
        exact (hsub q hq).1.pos
      rw [show 8*(a p*(l.map a).prod)=8*(l.map a).prod*a p by ring]
      exact (Nat.mul_le_mul_right _ h₁).trans (step hp hp5 hpos he)

/-- Every prime factor contributes its term, counted with multiplicity.
The final 8 accounts for the strict improvement when adjoining 3. -/
theorem product {m : ℕ} (hm : 1 < m) (ho : Odd m) (hv : IsPrimePow (a (3*m))) :
    8*(m.primeFactorsList.map a).prod ≤ a (3*m) := by
  obtain ⟨v,hv'⟩ := prime_power_at_multiple_of_three (dvd_mul_right ..) hv
  have hl := Nat.prod_primeFactorsList (show m≠0 by omega)
  have ha : a (3*m.primeFactorsList.prod)=2^v := by rw [hl,hv']
  have hp : ∀ p ∈ m.primeFactorsList, p.Prime ∧ 5 ≤ p := by
    intro p h
    obtain ⟨hp,hd⟩ := (Nat.mem_primeFactorsList (show m≠0 by omega)).mp h
    have h₂ : p ≠ 2 := by
      intro he
      rw [he] at hd
      obtain ⟨d,hd'⟩ := ho
      omega
    have h₃ : p ≠ 3 := by
      intro he
      rw [he] at hd
      exact no_nine (dvd_mul_right ..) hv (Nat.mul_dvd_mul_left 3 hd)
    have h₄ : p ≠ 4 := fun h => (by decide : ¬ Nat.Prime 4) (h ▸ hp)
    have := hp.two_le
    exact ⟨hp,by omega⟩
  have h := product_aux ha hp ((Nat.primeFactorsList_ne_nil m).mpr hm)
  rwa [hl] at h

end A211384Multiples
