import A211384Sharp
import A211384Research

/-!
# Constraints on hypothetical powers of four in A211384

For a prime p, the test uses a divisor of a(p-1), for example the term at
(p-1)/2. The multiplicative order modulo its radical captures all distinct
prime factors. Lifting bounds how much can be gained from repeated factors.

In the multiple-of-three branch a second test at 3p uses the same exponent j.
The final theorem explains why fixed divisibility tests alone cannot suffice.
-/

namespace A211384Orders

open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384Sharp Finset

/-- When the prime support of x already occurs at t, passing from t to
t*k can increase each multiplicity only by the corresponding one in k. -/
theorem lift_divisor {x t k : ℕ} (ht : 0 < t) (hk : 0 < k)
    (hx : x ∣ 4^(t*k)-1) (hs : ∀ q : ℕ, q.Prime → q ∣ x → q ∣ 4^t-1) :
    x ∣ (4^t-1)*k := by
  have ht1 : 1 < (4:ℕ)^t := one_lt_pow₀ (by decide) ht.ne'
  have hk1 : 1 < (4:ℕ)^(t*k) := one_lt_pow₀ (by decide) (Nat.mul_pos ht hk).ne'
  apply (Nat.dvd_iff_prime_pow_dvd_dvd _ _).mpr
  intro q i hq hi
  by_cases h0 : i = 0
  · simp [h0]
  have hq' : q ∣ x := (dvd_pow_self q h0).trans hi
  have hd := hs q hq hq'
  have hn : ¬ q ∣ 4^t := by
    intro h
    have h1 := Nat.dvd_sub h hd
    rw [show 4^t - (4^t-1) = 1 by omega] at h1
    exact hq.not_dvd_one h1
  have ho : Odd q := hq.odd_of_ne_two (by
    rintro rfl
    exact hn ((show 2 ∣ 4 by decide).trans (dvd_pow_self 4 ht.ne')))
  have : Fact q.Prime := ⟨hq⟩
  have hv := padicValNat.pow_sub_pow ho ht1 hd hn hk.ne'
  rw [one_pow, ← pow_mul] at hv
  have hqk := (padicValNat_dvd_iff_le (by omega : (4:ℕ)^(t*k)-1 ≠ 0)).mp
    (hi.trans hx)
  rw [hv] at hqk
  apply (hq.pow_dvd_iff_le_factorization (Nat.mul_ne_zero (by omega) hk.ne')).mpr
  simpa only [Nat.factorization_mul (by omega : (4:ℕ)^t-1 ≠ 0) hk.ne',
    Finsupp.add_apply, Nat.factorization_def _ hq] using hqk

open UniqueFactorizationMonoid

noncomputable def period (x : ℕ) := orderOf (4 : ZMod (radical x))

theorem period_spec (x : ℕ) : radical x ∣ 4^period x-1 := by
  have h : 1 ≡ 4^period x [MOD radical x] := by
    apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
    simp [period]
  exact (Nat.modEq_iff_dvd' (Nat.one_le_pow _ _ (by decide))).mp h

theorem forced {x j : ℕ} (hj : 0 < j) (hx : x ∣ 4^j-1) :
    0 < period x ∧ period x ∣ j ∧ x * period x ∣ (4^period x-1)*j := by
  have h4 : 1 < (4:ℕ)^j := one_lt_pow₀ (by decide) hj.ne'
  have hx0 := (Nat.pos_of_dvd_of_pos hx (by omega)).ne'
  have ht : period x ∣ j := by
    have hm : 1 ≡ 4^j [MOD radical x] :=
      (Nat.modEq_iff_dvd' h4.le).mpr (radical_dvd_self.trans hx)
    apply orderOf_dvd_iff_pow_eq_one.mpr
    simpa using ((ZMod.natCast_eq_natCast_iff _ _ _).mpr hm).symm
  have ht0 := Nat.pos_of_dvd_of_pos ht hj
  refine ⟨ht0,ht,?_⟩
  obtain ⟨k,rfl⟩ := ht
  have h := lift_divisor ht0 (Nat.pos_of_mul_pos_left hj) hx (by
    intro q hq hd
    apply dvd_trans _ (period_spec x)
    rw [Nat.radical_eq_prod_primeFactors]
    exact dvd_prod_of_mem id (Nat.mem_primeFactors.mpr ⟨hq,hd,hx0⟩))
  rw [mul_comm (period x) k,← mul_assoc]
  exact mul_dvd_mul h dvd_rfl

/-- The bound applies in particular to an lcm of earlier terms a(d) for d ∣ p-1. -/
theorem size_bound {p x j : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p)
    (hx : x ∣ a (p-1)) (he : a p = 4^j) :
    0 < period x ∧ period x ∣ j ∧
      64 * (x * period x)^3 ≤ (4^period x-1)^3 * p^4 := by
  have hu := OMA.A211384.prime_increment p hp3 hp
  have hj : 0 < j := by
    have : p ≤ a p := increasing.id_le p
    by_contra! h
    rw [show j = 0 by omega,pow_zero] at he
    omega
  have hx' : x ∣ 4^j-1 := by rw [← he,hu,Nat.add_sub_cancel]; exact hx
  obtain ⟨ht,hd,h⟩ := forced hj hx'
  refine ⟨ht,hd,?_⟩
  have h1 : 1 < (4:ℕ)^period x := one_lt_pow₀ (by decide) ht.ne'
  have h2 := Nat.le_of_dvd (Nat.mul_pos (by omega) hj) h
  calc
    _ ≤ 64 * ((4^period x-1)*j)^3 :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h2 _)
    _ = (4^period x-1)^3 * (64*j^3) := by rw [mul_pow]; ring
    _ ≤ _ := Nat.mul_le_mul_left _ (exponent_bound he)

private theorem room {t k : ℕ} (ht : 1 ≤ t) (hk : 3 ≤ k) (hj : 4 ≤ t*k) :
    (4^t-1)*k < 2^(t*k) := by
  by_cases ht1 : t = 1
  · subst t
    simp only [one_mul, pow_one] at *
    induction k, hj using Nat.le_induction with
    | base => decide
    | succ k hk ih =>
      rw [pow_succ]
      omega
  have hk' : k ≤ 2^(k-1) := by
    have := Nat.lt_two_pow_self (n:=k-1)
    omega
  have hu : 2*t + (k-1) ≤ t*k := by
    obtain ⟨u,rfl⟩ := Nat.exists_eq_add_of_le (show 2 ≤ t by omega)
    obtain ⟨v,rfl⟩ := Nat.exists_eq_add_of_le hk
    rw [show 3+v-1=2+v by omega]
    nlinarith
  have ha : 0 < (4:ℕ)^t := by positivity
  calc
    _ < 4^t*k := Nat.mul_lt_mul_of_pos_right (by omega) (by omega)
    _ ≤ 4^t*2^(k-1) := Nat.mul_le_mul_left _ hk'
    _ = 2^(2*t+(k-1)) := by rw [pow_add,pow_mul]; norm_num
    _ ≤ 2^(t*k) := Nat.pow_le_pow_right (by decide) hu

/-- A divisor at least as large as the square root of the power already
forces the full exponent, even after removing repeated prime factors. -/
theorem full_period {x j : ℕ} (hj : 4 ≤ j) (hx : x ∣ 4^j-1)
    (hlarge : 2^j ≤ x) : period x = j := by
  obtain ⟨ht,hd,_⟩ := forced (by omega) hx
  obtain ⟨k,hk⟩ := hd
  by_cases h1 : k = 1
  · simpa [h1] using hk.symm
  have hk2 : 2 ≤ k := by
    have := Nat.pos_of_mul_pos_left (by omega : 0 < period x*k)
    omega
  have hl : x ∣ (4^period x-1)*k := by
    apply lift_divisor ht (by omega) (by rwa [← hk])
    intro q hq hq'
    apply dvd_trans _ (period_spec x)
    have hx0 := (Nat.pos_of_dvd_of_pos hx (Nat.sub_pos_of_lt
      (one_lt_pow₀ (by decide : 1 < (4:ℕ)) (by omega : j ≠ 0)))).ne'
    rw [Nat.radical_eq_prod_primeFactors]
    exact dvd_prod_of_mem id (Nat.mem_primeFactors.mpr ⟨hq,hq',hx0⟩)
  have h4 : 1 < (4:ℕ)^period x := one_lt_pow₀ (by decide) ht.ne'
  have hlt : x < 2^j := by
    rw [hk]
    rcases hk2.eq_or_lt with hk' | hk'
    · subst k
      have hx2 : ¬ 2 ∣ x := by
        intro he
        have he' := he.trans hx
        have h2 : 2 ∣ 4^j := (by decide : 2 ∣ 4).trans (dvd_pow_self _ (by omega : j ≠ 0))
        have h4j : 0 < (4:ℕ)^j := by positivity
        omega
      have hc := (Nat.prime_two.coprime_iff_not_dvd.mpr hx2).symm
      have h1 := Nat.le_of_dvd (by omega : 0 < 4^period x-1) (hc.dvd_of_dvd_mul_right hl)
      rw [mul_comm, pow_mul]
      norm_num
      omega
    · exact (Nat.le_of_dvd (Nat.mul_pos (by omega) (by omega)) hl).trans_lt
        (room ht hk' (by omega))
  exact (hlarge.not_gt hlt).elim

/-- The halfway term determines the only possible exponent using just its
distinct prime factors whenever the upper estimate fits below its square. -/
theorem halfway {p b j : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) (hb : p = 2*b+1)
    (he : a p = 4^j) (h : A211384Research.envelope b b + 1 ≤ (a b)^2) :
    period (a b) = j := by
  obtain ⟨hp',_,_,⟨_,hu,hd⟩,_⟩ := A211384Research.candidate hp hp5 hb he
  have hj : 4 ≤ j := by
    have : p ≤ a p := increasing.id_le p
    by_contra! ht
    have := Nat.pow_le_pow_right (by decide : 0 < 4) (show j ≤ 3 by omega)
    omega
  apply full_period hj hd
  apply (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp
  rw [← pow_mul, mul_comm j,pow_mul]
  exact hu.trans h

/-- If the period of a(b) is smaller than j, the multiplier at 2b
must be at least a(b) and the exponent bound tightens for this period. -/
theorem alternative {p b j : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) (hb : p = 2*b+1)
    (he : a p = 4^j) :
    period (a b) = j ∨
      (2 * period (a b) ≤ j ∧ (a b)^2 ≤ a (p-1) ∧ 512 * period (a b)^3 ≤ p^4) := by
  by_cases h : period (a b) = j
  · exact Or.inl h
  right
  have hu := OMA.A211384.prime_increment p (by omega) hp
  have hd : a b ∣ a (p-1) := term_dvd ⟨2,by omega⟩
  obtain ⟨ht,hj,_⟩ := size_bound hp (by omega) hd he
  have hj4 : 4 ≤ j := by
    have hp' := (A211384Research.candidate hp hp5 hb he).1
    have : p ≤ a p := increasing.id_le p
    by_contra! ht
    have := Nat.pow_le_pow_right (by decide : 0 < 4) (show j ≤ 3 by omega)
    omega
  have ht2 : 2*period (a b) ≤ j := by
    obtain ⟨k,hk⟩ := hj
    have hk2 : 2 ≤ k := by
      by_contra! h1
      interval_cases k <;> simp_all
    rw [hk,Nat.mul_comm]
    exact Nat.mul_le_mul_left _ hk2
  have hh : a b < 2^j := lt_of_not_ge fun h' =>
    h (full_period hj4 (by rw [← he,hu,Nat.add_sub_cancel]; exact hd) h')
  have hsq := Nat.pow_lt_pow_left hh (by decide : 2 ≠ 0)
  rw [← pow_mul,mul_comm j,pow_mul] at hsq
  have h4 : a b^2 < 4^j := hsq
  have hbound := (Nat.mul_le_mul_left 64 (Nat.pow_le_pow_left ht2 3)).trans
    (exponent_bound he)
  rw [mul_pow,← mul_assoc] at hbound
  exact ⟨ht2,by omega,hbound⟩

/-- In the range where x is larger than both factors, a coprime split
is unavoidable. Each part is bounded below by x/(2^j+1). -/
theorem split_large {x j : ℕ} (hx : x ∣ 4^j-1) (hj : 0 < j)
    (hl : 2^j+1 < x) :
    ∃ u v : ℕ, u*v = x ∧ u.Coprime v ∧ u ∣ 2^j-1 ∧ v ∣ 2^j+1 ∧
      1 < u ∧ 1 < v ∧ x ≤ u*(2^j+1) ∧ x ≤ v*(2^j-1) := by
  have h2 : 1 < (2:ℕ)^j := Nat.one_lt_two_pow hj.ne'
  have hprod : 4^j-1 = (2^j-1)*(2^j+1) := by
    rw [show (4:ℕ) = 2*2 by decide, mul_pow, Nat.sub_mul, Nat.mul_add,
      Nat.mul_one, Nat.one_mul]
    omega
  rw [hprod] at hx
  obtain ⟨u,v,hu,hv,he⟩ := Nat.dvd_mul.mp hx
  have hcu : u ≤ 2^j-1 := Nat.le_of_dvd (by omega) hu
  have hcv := Nat.le_of_dvd (Nat.succ_pos _) hv
  have hu' : x ≤ u*(2^j+1) := he.symm.le.trans (Nat.mul_le_mul_left _ hcv)
  have hv' : x ≤ v*(2^j-1) := by
    rw [← he,Nat.mul_comm u v]
    exact Nat.mul_le_mul_left v hcu
  have hcop : Nat.Coprime (2^j-1) (2^j+1) := by
    apply Nat.coprime_of_dvd'
    intro q hq h1 h2'
    have hq2 := Nat.dvd_sub h2' h1
    rw [show 2^j+1-(2^j-1) = 2 by omega] at hq2
    obtain rfl := (Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp hq2
    have := dvd_pow_self (2:ℕ) hj.ne'
    omega
  refine ⟨u,v,he,(hcop.of_dvd_left hu).of_dvd_right hv,hu,hv,?_,?_,hu',hv'⟩
  · by_contra! h
    have := Nat.mul_le_mul_right (2^j+1) h
    omega
  · by_contra! h
    have := Nat.mul_le_mul_right (2^j-1) h
    omega

/-- In a prime pair b, 2b+1, the boundary x = 2^j+1 cannot occur.
The previous term at b-1 is divisible by a(2) = 3. -/
theorem pair_split {p b j : ℕ} (hp : p.Prime) (hb : b.Prime) (hb3 : 3 ≤ b)
    (he : p = 2*b+1) (hj : a p = 4^j)
    (h : A211384Research.envelope b b + 1 ≤ (a b)^2) :
    period (a b) = j ∧
    ∃ u v : ℕ, u*v = a b ∧ u.Coprime v ∧ u ∣ 2^j-1 ∧ v ∣ 2^j+1 ∧
      1 < u ∧ 1 < v ∧ a b ≤ u*(2^j+1) ∧ a b ≤ v*(2^j-1) := by
  obtain ⟨hlt,hupper,hdiv⟩ := A211384Research.passes_of_power hp (by omega) he hj
  have h2 : 2 ∣ b-1 := by obtain ⟨t,ht⟩ := hb.odd_of_ne_two (by omega); omega
  have h3 := (by decide : 3 ∣ a 2).trans (term_dvd h2)
  have ha := OMA.A211384.prime_increment b hb3 hb
  have hj0 : 0 < j := by
    by_contra! ht
    rw [show j = 0 by omega, pow_zero] at hlt
    omega
  have hl : 2^j ≤ a b := by
    apply (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp
    rw [← pow_mul,mul_comm j,pow_mul]
    exact hupper.trans h
  have hne : a b ≠ 2^j+1 := by
    intro heq
    have hd : 3 ∣ 2^j := by rwa [show 2^j = a (b-1) by omega]
    exact (by decide : ¬ 3 ∣ 2) (Nat.prime_three.dvd_of_dvd_pow hd)
  have ho : ¬ 2 ∣ a b := by
    intro h'
    have := h'.trans hdiv
    have h4 := (by decide : 2 ∣ 4).trans (dvd_pow_self 4 hj0.ne')
    omega
  have := dvd_pow_self (2:ℕ) hj0.ne'
  exact ⟨halfway hp (by omega) he hj h,split_large hdiv hj0 (by omega)⟩


/-- When 2^n = k*y + z with odd remainder z at most the
quotient and quotient smaller than y, the order of two modulo y is at least n. Equality
requires remainder one. -/
theorem long_order {y n k z : ℕ} (hy : Odd y) (hn : 0 < n)
    (hz : Odd z) (hz' : z ≤ k) (hk : k < y)
    (he : 2^n = k*y+z) :
    n ≤ orderOf (2 : ZMod y) ∧ (orderOf (2 : ZMod y) = n → z = 1) := by
  let t := orderOf (2 : ZMod y)
  have hpos : 0 < t := by
    have h : (2:ZMod y)^y.totient = 1 := by
      simpa using (ZMod.natCast_eq_natCast_iff _ _ _).mpr
        (Nat.ModEq.pow_totient hy.coprime_two_left)
    exact Nat.pos_of_dvd_of_pos (orderOf_dvd_iff_pow_eq_one.mpr h)
      (Nat.totient_pos.mpr (by omega))
  have hsmall : 2^n < y^2 := by
    nlinarith [Nat.mul_le_mul_right y (show k+1 ≤ y by omega)]
  have hrem (h : t ≤ n) : n%t = 0 ∧ z = 1 := by
    have hhalf : n%t+n%t ≤ n := by
      have hq := Nat.div_add_mod n t
      have h1 := Nat.mul_le_mul_left t (Nat.div_pos h hpos)
      have h2 := Nat.mod_lt n hpos
      omega
    have hlt : 2^(n%t) < y := by
      apply (Nat.pow_lt_pow_iff_left (by decide : 2 ≠ 0)).mp
      rw [← pow_mul,mul_two]
      exact (Nat.pow_le_pow_right (by decide) hhalf).trans_lt hsmall
    have hc : 2^(n%t) ≡ 2^n [MOD y] := by
      apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
      simpa only [Nat.cast_pow,Nat.cast_ofNat,t] using pow_mod_orderOf (2:ZMod y) n
    have hm : 2^n ≡ z [MOD y] := by rw [he]; simp [Nat.ModEq,Nat.add_mod]
    have heq := (hc.trans hm).eq_of_lt_of_lt hlt (by omega)
    have h0 : n%t = 0 := by
      by_contra h0
      have hd := dvd_pow_self 2 h0
      rw [heq] at hd
      rw [Nat.odd_iff] at hz
      omega
    exact ⟨h0, by rw [← heq,h0,pow_zero]⟩
  constructor
  · by_contra! h
    have h' : t < n := h
    have := (hrem h'.le).1
    have hd := Nat.dvd_of_mod_eq_zero this
    have h2 : t+t ≤ n := by
      obtain ⟨s,hs⟩ := hd
      have hs2 : 2 ≤ s := by
        by_contra! hs'
        interval_cases s <;> simp_all
      simpa [two_mul,mul_two] using (Nat.mul_le_mul_left t hs2).trans hs.ge
    have hle : 2^t < y := by
      apply (Nat.pow_lt_pow_iff_left (by decide : 2 ≠ 0)).mp
      rw [← pow_mul,mul_two]
      exact (Nat.pow_le_pow_right (by decide) h2).trans_lt hsmall
    have hone : 2^t ≡ 1 [MOD y] := by
      apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
      simp [t]
    have hgt := Nat.one_lt_two_pow hpos.ne'
    exact hgt.ne' (hone.eq_of_lt_of_lt hle (by omega))
  · intro h
    exact (hrem h.le).2

/-- In a prime pair b and p = 2b+1 write a(b-1) = 2^r*y with y odd.
The doubling multiplier k satisfies k+1 = 2^r*z with z odd. If k < y
then the order of two modulo y must be at least 2*j-r, with equality
only for k+1 = 2^r. -/
theorem predecessor {p b j r y k : ℕ} (hp : p.Prime) (hb : b.Prime) (hb3 : 3 ≤ b)
    (he : p = 2*b+1) (hj : a p = 4^j) (hy : Odd y)
    (hr : a (b-1) = 2^r*y) (hk : a (p-1) = k*a b) :
    0 < r ∧ r < 2*j ∧ 3 ∣ k ∧
    ∃ z : ℕ, Odd z ∧ k+1 = 2^r*z ∧ 2^(2*j-r) = k*y+z ∧
      (k < y → 2*j-r ≤ orderOf (2 : ZMod y) ∧
        (orderOf (2 : ZMod y) = 2*j-r → k+1 = 2^r)) := by
  have hpp := OMA.A211384.prime_increment p (by omega) hp
  have hbb := OMA.A211384.prime_increment b hb3 hb
  have hj0 : 0 < j := by
    have hp' : p ≤ a p := increasing.id_le p
    by_contra! h
    rw [show j=0 by omega,pow_zero] at hj
    omega
  have h2 : 2 ∣ b-1 := by obtain ⟨u,hu⟩ := hb.odd_of_ne_two (by omega); omega
  have h3 := (by decide : 3 ∣ a 2).trans (term_dvd h2)
  have h3k : 3 ∣ k := by
    have hd := (by decide : 3 ∣ a 2).trans (term_dvd (show 2 ∣ p-1 by omega))
    rw [hk,hbb,Nat.mul_add,Nat.mul_one] at hd
    have h := dvd_mul_of_dvd_right h3 k
    omega
  have ht : 2^(2*j) = k*a b+1 := by rw [pow_mul,← hk,← hpp,hj]; rfl
  have ho : ¬ 2 ∣ k*a b := by
    have := dvd_pow_self 2 (show 2*j ≠ 0 by omega)
    omega
  have hkodd : Odd k := Nat.odd_iff.mpr (by
    have h : ¬ 2 ∣ k := fun h => ho (dvd_mul_of_dvd_left h _)
    omega)
  have hr0 : 0 < r := by
    have h : ¬ 2 ∣ a b := fun h => ho (dvd_mul_of_dvd_right h _)
    by_contra! h0
    rw [show r=0 by omega,pow_zero,one_mul] at hr
    rw [Nat.odd_iff] at hy
    omega
  have hrj : r < 2*j := by
    apply (Nat.pow_lt_pow_iff_right (by decide : 1 < (2:ℕ))).mp
    have hlarge := increasing (show b < p by omega)
    calc
      _ ≤ 2^r*y := Nat.le_mul_of_pos_right _ (Odd.pos hy)
      _ = a (b-1) := hr.symm
      _ < a p := by omega
      _ = 2^(2*j) := by rw [hj,pow_mul]; rfl
  have hm : 2^r * 2^(2*j-r) = 2^r * (k*y) + (k+1) := by
    rw [← pow_add,Nat.add_sub_of_le hrj.le,ht,hbb,hr]
    ring
  have hd : 2^r ∣ k+1 := (Nat.dvd_add_right (dvd_mul_right _ _)).mp (hm ▸ dvd_mul_right _ _)
  obtain ⟨z,hz⟩ := hd
  rw [hz,← Nat.mul_add] at hm
  have heq := Nat.eq_of_mul_eq_mul_left (by positivity : 0 < (2:ℕ)^r) hm
  have hzodd : Odd z := by
    have h := hkodd.mul hy
    rw [Nat.odd_iff] at h ⊢
    have := dvd_pow_self 2 (show 2*j-r ≠ 0 by omega)
    omega
  have hzk : z ≤ k := by
    have h2 := Nat.mul_le_mul_right z (show 2 ≤ 2^r from Nat.one_lt_two_pow hr0.ne')
    have := hkodd.pos
    omega
  refine ⟨hr0,hrj,h3k,z,hzodd,hz,heq,fun hy' => ?_⟩
  obtain ⟨hle,he'⟩ := long_order hy (by omega) hzodd hzk hy' heq
  exact ⟨hle,fun ht' => by rw [hz,he' ht',mul_one]⟩

/-- An exact equality of orders in the preceding test forces the halfway
term to be a geometric sum. The number of summands is 1 modulo 3. -/
theorem exceptional_sum {p b j r y k : ℕ} (hp : p.Prime) (hb : b.Prime) (hb3 : 3 ≤ b)
    (he : p = 2*b+1) (hj : a p = 4^j) (hy : Odd y)
    (hr : a (b-1) = 2^r*y) (hk : a (p-1) = k*a b)
    (hl : k < y) (heq : orderOf (2 : ZMod y) = 2*j-r) :
    ∃ s m : ℕ, 0 < s ∧ 4 ≤ m ∧ m % 3 = 1 ∧ j = s*m ∧ k+1 = 4^s ∧
      a b = ∑ i ∈ range m, (4^s)^i ∧ Nat.gcd k (a (b-1)) ∣ m-1 := by
  obtain ⟨hr0,hrj,h3,_,_,_,_,ht⟩ := predecessor hp hb hb3 he hj hy hr hk
  have he' := (ht hl).2 heq
  have hr2 : 2 ∣ r := by
    by_contra h
    have hodd : 2^r % 3 = 2 := by
      rw [show r = 2*(r/2)+1 by omega,pow_add,pow_mul]
      norm_num [Nat.mul_mod,Nat.pow_mod]
    omega
  obtain ⟨s,hs⟩ := hr2
  have he4 : k+1 = 4^s := by rw [he',hs,pow_mul]; rfl
  have h4 : 4^j-1 = a b*k := by
    rw [← hj,OMA.A211384.prime_increment p (by omega) hp,Nat.add_sub_cancel,hk,mul_comm]
  have hd : 4^s-1 ∣ 4^j-1 := by rw [← he4,Nat.add_sub_cancel,h4]; exact dvd_mul_left ..
  have hsj : s ∣ j := by
    have h := Nat.mod_eq_zero_of_dvd hd
    rw [Nat.pow_sub_one_mod_pow_sub_one] at h
    apply Nat.dvd_of_mod_eq_zero
    by_contra hz
    have := one_lt_pow₀ (by decide : 1 < (4:ℕ)) hz
    omega
  obtain ⟨m,hm⟩ := hsj
  have hm1 : 1 < m := by
    by_contra! h
    have h' := Nat.mul_le_mul_left s h
    omega
  have hk0 : 0 < k := by have := Nat.one_lt_two_pow hr0.ne'; omega
  have hsum : a b = ∑ i ∈ range m, (k+1)^i := by
    apply Nat.eq_of_mul_eq_mul_right hk0
    have h := geom_sum_mul_add k m
    rw [he4,← pow_mul,← hm] at h
    rw [he4]
    omega
  have hmod : a b ≡ m [MOD k] := by
    have hi (i : ℕ) (_ : i ∈ range m) : (k+1)^i ≡ 1 [MOD k] := by
      simpa using (show k+1 ≡ 1 [MOD k] by simp [Nat.ModEq]).pow i
    rw [hsum]
    simpa using Nat.ModEq.sum hi
  have hb2 : 2 ∣ b-1 := by obtain ⟨t,ht⟩ := hb.odd_of_ne_two (by omega); omega
  have h3' := (show 3 ∣ a 2 by decide).trans (term_dvd hb2)
  have hdiv (d : ℕ) (hd : d ∣ k) (hd' : d ∣ a (b-1)) : d ∣ m-1 := by
    have h : 1 ≡ a b [MOD d] := by
      rw [OMA.A211384.prime_increment b hb3 hb,Nat.modEq_iff_dvd' (by omega),Nat.add_sub_cancel]
      exact hd'
    exact (Nat.modEq_iff_dvd' hm1.le).mp (h.trans (hmod.of_dvd hd))
  have := hdiv 3 h3 h3'
  rw [he4] at hsum
  exact ⟨s,m,by omega,by omega,by omega,hm,he4,hsum,
    hdiv _ (Nat.gcd_dvd_left ..) (Nat.gcd_dvd_right ..)⟩

/-- A test using only terms at indices at most b. The first inequality
would force k < y. The second rules out the resulting lower bound on
the order without needing to know j or k. -/
theorem exclude_predecessor {p b r y : ℕ} (hp : p.Prime) (hb : b.Prime) (hb3 : 3 ≤ b)
    (he : p = 2*b+1) (hy : Odd y) (hr : a (b-1) = 2^r*y)
    (hu : A211384Research.envelope b b < y*a b)
    (ht : (2:ℕ)^(r + orderOf (2 : ZMod y)) ≤ 3*a b) (j : ℕ) : a p ≠ 4^j := by
  intro hj
  obtain ⟨k,hk⟩ := term_dvd (show b ∣ p-1 from ⟨2, by omega⟩)
  rw [Nat.mul_comm] at hk
  have hem := A211384Research.envelope_bound b b (by omega)
  rw [show b+b=p-1 by omega,hk] at hem
  have hky : k < y := lt_of_not_ge fun h => hu.not_ge
    ((Nat.mul_le_mul_right _ h).trans hem)
  obtain ⟨_,_,h3,_,_,_,_,h⟩ := predecessor hp hb hb3 he hj hy hr hk
  have hpos : 0 < k := Nat.pos_of_mul_pos_right
    (hk ▸ (show 0 < a (p-1) from lt_of_lt_of_le (show 0 < p-1 by omega) (increasing.id_le (p-1))))
  have hle := (h hky).1
  have hl := Nat.pow_le_pow_right (by decide : 0 < 2)
    (show 2*j ≤ r + orderOf (2 : ZMod y) by omega)
  rw [pow_mul,show (2:ℕ)^2=4 by decide,← hj,
    OMA.A211384.prime_increment p (by omega) hp,hk] at hl
  have h3' := Nat.mul_le_mul_right (a b) (Nat.le_of_dvd hpos h3)
  omega

end A211384Orders

namespace A211384Triple
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384Sharp

/-- At 3p, taking the next multiple of a(p) suffices when a(p) is a positive
power of four. Thus the width of the allowed interval is exactly a(p). -/
theorem triple_modulus {p j : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) (he : a p = 4^j) :
    (3*p).properDivisors.lcm a = a p := by
  have hj : j ≠ 0 := by
    have : p ≤ a p := increasing.id_le p
    rintro rfl
    rw [pow_zero] at he
    omega
  have h3 : a 3 ∣ a p := by
    rw [show a 3 = 4 by decide, he]
    exact dvd_pow_self _ hj
  apply Nat.dvd_antisymm
  · apply Finset.lcm_dvd
    intro d hd
    obtain ⟨⟨m,hm⟩,hlt⟩ := Nat.mem_properDivisors.mp hd
    have hdm : p ∣ d*m := hm ▸ dvd_mul_left ..
    rcases hp.dvd_mul.mp hdm with h | h
    · obtain ⟨r,rfl⟩ := h
      have hr : r*m = 3 := by
        apply Nat.eq_of_mul_eq_mul_left hp.pos
        rw [← mul_assoc,← hm,Nat.mul_comm]
      rcases (Nat.dvd_prime Nat.prime_three).mp (show r ∣ 3 from ⟨m,hr.symm⟩) with h|h
      · rw [h,mul_one]
      rw [h,mul_comm p 3] at hlt
      exact (lt_irrefl _ hlt).elim
    · obtain ⟨r,rfl⟩ := h
      have hr : d*r = 3 := by
        apply Nat.eq_of_mul_eq_mul_left hp.pos
        rw [mul_left_comm,← hm,Nat.mul_comm]
      exact (term_dvd (show d ∣ 3 from ⟨r,hr.symm⟩)).trans h3
  · exact Finset.dvd_lcm (Nat.mem_properDivisors.mpr ⟨dvd_mul_left ..,by omega⟩)

/-- Every power of two at 3p leaves a small positive remainder modulo
the term halfway to 3p. That term is larger than the entire allowed gap. -/
theorem triple_remainder {p j s : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p)
    (he : a p = 4^j) (hs : a (3*p) = 2^s) :
    let b := (3*p-1)/2
    2*j < s ∧ 8*s^3 ≤ (3*p)^4 ∧
    0 < 2^s % a b ∧ 2^s % a b ≤ 4^j ∧ 4^j < a b ∧
    2^s ≤ A211384Research.envelope b b + 4^j := by
  let b := (3*p-1)/2
  obtain ⟨k,hk⟩ := hp.odd_of_ne_two (by omega)
  have hb : 2*b = 3*p-1 := by unfold b; omega
  have hd : a b ∣ a (3*p-1) := term_dvd ⟨2,by omega⟩
  have hl := increasing (show p < b by omega)
  have hu := increasing (show 3*p-1 < 3*p by omega)
  have hbs := increasing (show p < 3*p by omega)
  have hstep := A211384Research.step_bound (3*p) (by omega)
  rw [A211384Research.modulus, triple_modulus hp hp5 he, he,hs] at hstep
  have hem := A211384Research.envelope_bound b b (by omega)
  rw [show b+b = 3*p-1 by omega] at hem
  have hsmall : 2^s-a (3*p-1) < a b := by omega
  have hm : 2^s % a b = 2^s-a (3*p-1) := by
    have h : 2^s = 2^s-a (3*p-1)+a (3*p-1) := by omega
    conv_lhs => rw [h, Nat.add_mod, Nat.mod_eq_zero_of_dvd hd, Nat.mod_eq_of_lt hsmall,
      Nat.add_zero,Nat.mod_eq_of_lt hsmall]
  have hsj : 2*j < s := by
    apply (Nat.pow_lt_pow_iff_right (by decide : 1 < (2:ℕ))).mp
    rw [pow_mul]
    exact (show 4^j < 2^s by omega)
  have hcap : 8*s^3 ≤ (3*p)^4 := by
    have h := growth (3*p)
    rw [hs] at h
    have h' := (Nat.pow_le_pow_iff_right (by decide : 1 < (2:ℕ))).mp h
    have hb' : (budget (3*p) : ℝ) ≤ weight (3*p)/2 := by
      unfold budget
      rw [if_neg (by omega : 3*p ≠ 2),Nat.add_zero]
      exact Nat.floor_le (by unfold weight root; positivity)
    have hle : (2:ℝ)*s ≤ weight (3*p) := by
      have : (s : ℝ) ≤ budget (3*p) := by exact_mod_cast h'
      linarith
    have ht := pow_le_pow_left₀ (by positivity) hle 3
    have hw : weight (3*p)^3 = (↑(3*p:ℕ):ℝ)^4 := by
      rw [weight, mul_pow,root, ← Real.rpow_mul_natCast (by positivity)]
      norm_num
      ring
    rw [mul_pow,hw] at ht
    exact_mod_cast ht
  have hr1 : 0 < 2^s % a b := by omega
  have hr2 : 2^s % a b ≤ 4^j := by omega
  have hr3 : 4^j < a b := by omega
  have hr4 : 2^s ≤ A211384Research.envelope b b + 4^j := by omega
  exact ⟨hsj,hcap,hr1,hr2,hr3,hr4⟩

/-- A counterexample in the multiple-of-three branch must pass both tests
for every prime other than three dividing n. -/
theorem necessary {n p : ℕ} (hn : 3 ∣ n) (ho : ¬ 2 ∣ n) (hv : IsPrimePow (a n))
    (hp : p.Prime) (hp5 : 5 ≤ p) (hd : p ∣ n) :
    ∃ j s : ℕ, a p = 4^j ∧ a (3*p) = 2^s ∧
      64*j^3 ≤ p^4 ∧ 2*j < s ∧ 8*s^3 ≤ (3*p)^4 ∧
      0 < 2^s % a ((3*p-1)/2) ∧ 2^s % a ((3*p-1)/2) ≤ 4^j ∧
      4^j < a ((3*p-1)/2) ∧
      2^s ≤ A211384Research.envelope ((3*p-1)/2) ((3*p-1)/2) + 4^j := by
  obtain ⟨j,hj⟩ := A211384Research.prime_divisor_term_is_power_of_four hn ho hv hp hd
  obtain ⟨k,hk⟩ := A211384Research.prime_power_at_multiple_of_three hn hv
  have hcp : Nat.Coprime 3 p := Nat.prime_three.coprime_iff_not_dvd.mpr (by
    intro h
    rcases (Nat.dvd_prime hp).mp h with h|h <;> omega)
  have h3p : a (3*p) ∣ 2^k := by rw [hk]; exact term_dvd (hcp.mul_dvd_of_dvd_of_dvd hn hd)
  obtain ⟨s,_,hs⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp h3p
  exact ⟨j,s,hj,hs,exponent_bound hj,triple_remainder hp hp5 hj hs⟩

end A211384Triple

namespace A211384PrefixLimit

open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1

/-- Any fixed prefix misses arbitrarily large primes in the target class.
At these primes only 1 and 2 from the prefix can divide p-1. -/
theorem avoid (B N : ℕ) :
    ∃ p > N, p.Prime ∧ p%12 = 11 ∧ ∀ d ≤ B, d ∣ p-1 → d ∣ 2 := by
  let m := 12 * B.factorial
  have hm : 0 < m := Nat.mul_pos (by decide) (Nat.factorial_pos B)
  have hc : (m-1).Coprime m := (Nat.coprime_self_sub_left hm).mpr (by simp)
  obtain ⟨p,hp,hpr,h⟩ := Nat.forall_exists_prime_gt_and_modEq N hm.ne' hc
  have hd : m ∣ p+1 := by
    apply ((h.add_right 1).dvd_iff dvd_rfl).mpr
    rw [Nat.sub_add_cancel hm]
  have h12 : 12 ∣ p+1 := (dvd_mul_right 12 B.factorial).trans hd
  refine ⟨p,hp,hpr,by omega,?_⟩
  intro d hdb hdp
  have hd0 : 0 < d := Nat.pos_of_dvd_of_pos hdp (by omega)
  have ha : d ∣ p+1 :=
    (Nat.dvd_factorial hd0 hdb).trans ((dvd_mul_left B.factorial 12).trans hd)
  have := Nat.dvd_sub ha hdp
  rwa [show p+1-(p-1) = 2 by omega] at this

/-- Even if an arbitrary lower exponent cutoff is imposed, the bound
64*j^3 ≤ p^4 and every earlier-term divisibility test from a fixed
prefix are simultaneously consistent with exponents of size p. -/
theorem passes_fixed (B N : ℕ) :
    ∃ p > N, p.Prime ∧ p%12 = 11 ∧
      ∀ j : ℕ, 0 < j → j ≤ p →
        64*j^3 ≤ p^4 ∧ ∀ d ≤ B, d ∣ p-1 → a d ∣ 4^j-1 := by
  obtain ⟨p,hp,hpr,hres,h⟩ := avoid B (N+64)
  refine ⟨p,by omega,hpr,hres,?_⟩
  intro j _ hj
  refine ⟨?_,?_⟩
  · rw [pow_succ' p 3]
    exact Nat.mul_le_mul (by omega) (Nat.pow_le_pow_left hj 3)
  intro d hdb hd
  have h3 : 3 ∣ 4^j-1 := by
    have h' := Nat.pow_sub_one_dvd_pow_sub_one 4 (one_dvd j)
    simpa using h'
  exact (term_dvd (h d hdb hd)).trans (by rw [show a 2 = 3 by decide]; exact h3)


end A211384PrefixLimit
