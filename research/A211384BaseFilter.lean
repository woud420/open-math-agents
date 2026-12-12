import A211384Fifty
import A211384PrimeExponent

/-!
# Small prime factors of p-1 when a(p) = 4^j and j is a prime power

If the base is r and d is an odd prime dividing p-1, the terms at d
and 2d force r to divide gcd(a(d)-1, a(2d)-3). The order of 4 modulo
a(2d) is a power of r. Its exponent is at most the bit length of a(2d).
This gives a finite test independent of p and of the size of j.
-/

namespace A211384Base
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384Fifty

private def power (b m : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 1
  | k+1, n =>
    let u := power b m k (n/2)
    (u*u * (if n%2=0 then 1 else b)) % m

private theorem power_eq (b m k n : ℕ) (hn : n < 2^k) :
    (power b m k n : ZMod m) = (b:ZMod m)^n := by
  induction k generalizing n with
  | zero =>
    have : n = 0 := by simpa using hn
    rw [this,power,pow_zero,Nat.cast_one]
  | succ k ih =>
    have h := ih (n/2) (by rw [pow_succ] at hn; omega)
    rw [power, ZMod.natCast_mod, Nat.cast_mul,Nat.cast_mul,h,← pow_add]
    split
    · rw [Nat.cast_one,mul_one,show n/2+n/2 = n by omega]
    · rw [← pow_succ,show n/2+n/2+1 = n by omega]

def test (x g : ℕ) : Bool :=
  let t := g^207
  power 4 x (Nat.log2 t + 1) t % x != 1

private def row (d : ℕ) : Bool :=
  let x := lookup (2*d)
  let y := lookup d
  x%2 == 0 || y%3 == 0 || d == 7 || d == 61 || test x (Nat.gcd (y-1) (x-3))

private def block (start : ℕ) : ℕ → Bool
  | 0 => true
  | i+1 => block start i && row (7+2*(start+i))

set_option maxRecDepth 32000
set_option maxHeartbeats 8000000

private theorem append {s i len : ℕ} (h : block s i = true)
    (h' : block (s+i) len = true) : block s (i+len) = true := by
  induction len with
  | zero => exact h
  | succ j ih =>
    rw [block,Bool.and_eq_true] at h'
    rw [Nat.add_succ,block,ih h'.1,← Nat.add_assoc s i j,h'.2]; rfl

private theorem step1 : block 0 500 = true := by
  decide +kernel

private theorem step2 : block 0 1000 = true := by
  exact append (len:=500) step1 (by decide +kernel)

private theorem step3 : block 0 1500 = true := by
  exact append (len:=500) step2 (by decide +kernel)

private theorem step4 : block 0 2000 = true := by
  exact append (len:=500) step3 (by decide +kernel)

private theorem step5 : block 0 2500 = true := by
  exact append (len:=500) step4 (by decide +kernel)

private theorem step6 : block 0 3000 = true := by
  exact append (len:=500) step5 (by decide +kernel)

private theorem step7 : block 0 3500 = true := by
  exact append (len:=500) step6 (by decide +kernel)

private theorem step8 : block 0 4000 = true := by
  exact append (len:=500) step7 (by decide +kernel)

private theorem step9 : block 0 4500 = true := by
  exact append (len:=500) step8 (by decide +kernel)

private theorem step10 : block 0 5000 = true := by
  exact append (len:=500) step9 (by decide +kernel)

private theorem step11 : block 0 5500 = true := by
  exact append (len:=500) step10 (by decide +kernel)

private theorem step12 : block 0 6000 = true := by
  exact append (len:=500) step11 (by decide +kernel)

private theorem step13 : block 0 6500 = true := by
  exact append (len:=500) step12 (by decide +kernel)

private theorem step14 : block 0 7000 = true := by
  exact append (len:=500) step13 (by decide +kernel)

private theorem step15 : block 0 7500 = true := by
  exact append (len:=500) step14 (by decide +kernel)

private theorem step16 : block 0 8000 = true := by
  exact append (len:=500) step15 (by decide +kernel)

private theorem step17 : block 0 8500 = true := by
  exact append (len:=500) step16 (by decide +kernel)

private theorem step18 : block 0 9000 = true := by
  exact append (len:=500) step17 (by decide +kernel)

private theorem step19 : block 0 9500 = true := by
  exact append (len:=500) step18 (by decide +kernel)

private theorem step20 : block 0 10000 = true := by
  exact append (len:=500) step19 (by decide +kernel)

private theorem step21 : block 0 10500 = true := by
  exact append (len:=500) step20 (by decide +kernel)

private theorem step22 : block 0 11000 = true := by
  exact append (len:=500) step21 (by decide +kernel)

private theorem step23 : block 0 11500 = true := by
  exact append (len:=500) step22 (by decide +kernel)

private theorem step24 : block 0 12000 = true := by
  exact append (len:=500) step23 (by decide +kernel)

private theorem step25 : block 0 12497 = true := by
  exact append (len:=497) step24 (by decide +kernel)

private theorem row_of_block {s i j : ℕ} (h : block s i = true) (hj : j < i) :
    row (7+2*(s+j)) = true := by
  induction i with
  | zero => omega
  | succ i ih =>
    rw [block,Bool.and_eq_true] at h
    by_cases he : j = i
    · rw [he]; exact h.2
    · exact ih h.1 (by omega)

theorem checked {d : ℕ} (hl : 7 ≤ d) (hu : d ≤ 25000) (ho : Odd d)
    (h2 : ¬ 2 ∣ a (2*d)) (h3 : ¬ 3 ∣ a d) (h7 : d ≠ 7) (h61 : d ≠ 61) :
    test (a (2*d)) (Nat.gcd (a d-1) (a (2*d)-3)) = true := by
  rw [Nat.odd_iff] at ho
  have hx := row_of_block (j:=(d-7)/2) step25 (by omega)
  rw [show 7+2*(0+(d-7)/2)=d by omega,row,exact_lookup _ (by omega) (by omega),
    exact_lookup _ (by omega) (by omega)] at hx
  simp only [Bool.or_eq_true,beq_iff_eq] at hx
  rcases hx with (((h|h)|h)|h)|h
  · exact (h2 (Nat.dvd_of_mod_eq_zero h)).elim
  · exact (h3 (Nat.dvd_of_mod_eq_zero h)).elim
  · exact (h7 h).elim
  · exact (h61 h).elim
  · exact h

/-- Removing the forced factor 3 works for every prime base. If there
is a second factor 3, the order modulo 9 already forces r = 3. -/
theorem base_dvd {p d r k : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p)
    (hd : d.Prime) (hd3 : 3 ≤ d) (hdp : 2*d ∣ p-1) (hr : r.Prime)
    (he : a p = 4^(r^k)) :
    r ∣ Nat.gcd (a d-1) (a (2*d)-3) := by
  have hdp' : d ∣ p-1 := (dvd_mul_left ..).trans hdp
  have hd1 := A211384PrimeExponent.preceding hp hp3 hd hd3 hdp' hr he
  apply Nat.dvd_gcd
  · rwa [OMA.A211384.prime_increment d hd3 hd,Nat.add_sub_cancel]
  have h3 := (show 3 ∣ a 2 by decide).trans (term_dvd (dvd_mul_right 2 d))
  by_cases h9 : 9 ∣ a (2*d)
  · have h3r : 3 ∣ r^k := A211384PrimeExponent.period hp hp3 hdp h9
      (by decide) (by decide) (by decide) he
    have h : r = 3 := ((Nat.dvd_prime hr).mp
      (Nat.prime_three.dvd_of_dvd_pow h3r)).resolve_left (by decide) |>.symm
    rw [h]
    omega
  obtain ⟨w,hw⟩ := h3
  have hc : w.Coprime (4^1-1) := by
    change w.Coprime 3
    apply Nat.Coprime.symm
    apply Nat.prime_three.coprime_iff_not_dvd.mpr
    intro h
    rw [hw] at h9
    exact h9 (Nat.mul_dvd_mul_left 3 h)
  have hw' : w ∣ 4^(r^k*1)-1 := by
    rw [mul_one,← he,OMA.A211384.prime_increment p hp3 hp,Nat.add_sub_cancel]
    exact (show w ∣ a (2*d) by rw [hw]; exact dvd_mul_left ..).trans (term_dvd hdp)
  have hh := (A211384PrimeExponent.forced_residue hr (by decide : 0 < 1) hw' hc).mul_left 3
  rw [mul_one,← hw] at hh
  apply (Nat.modEq_iff_dvd' ?_).mp hh
  exact Nat.le_of_dvd (A211384Research.positive _ (by omega)) (by rw [hw]; exact dvd_mul_right ..)

theorem test_ne {x g : ℕ} (hx : 1 < x) (hd : orderOf (4:ZMod x) ∣ g^207) :
    test x g ≠ true := by
  intro h
  have hpow : (4:ZMod x)^(g^207) = 1 := orderOf_dvd_iff_pow_eq_one.mp hd
  have ht := (power_eq 4 x _ (g^207) Nat.lt_log2_self).trans (by simpa using hpow)
  rw [← Nat.cast_one (R:=ZMod x),ZMod.natCast_eq_natCast_iff,Nat.ModEq,Nat.mod_eq_of_lt hx] at ht
  exact (bne_iff_ne.mp h) ht

/-- For a general exponent, the same computation forces a prime divisor
of the order that does not divide the gcd of the two earlier differences. -/
theorem outside {x g : ℕ} (hx : 1 < x) (hu : x ≤ 2^207)
    (hpos : 0 < orderOf (4:ZMod x)) (ht : test x g = true) :
    ∃ r : ℕ, r.Prime ∧ r ∣ orderOf (4:ZMod x) ∧ ¬ r ∣ g := by
  have : NeZero x := ⟨by omega⟩
  by_contra! hall
  have hbound : orderOf (4:ZMod x) ≤ x := by
    simpa only [ZMod.card] using (orderOf_le_card_univ (x:=(4:ZMod x)))
  have hd : orderOf (4:ZMod x) ∣ g^207 := by
    apply (Nat.dvd_iff_prime_pow_dvd_dvd _ _).mpr
    intro r k hr hk
    by_cases h : k = 0
    · rw [h,pow_zero]; exact one_dvd _
    have hg := hall r hr ((dvd_pow_self _ h).trans hk)
    have hk' := (Nat.pow_le_pow_iff_right (by decide : 1 < (2:ℕ))).mp
      ((Nat.pow_le_pow_left hr.two_le k).trans ((Nat.le_of_dvd hpos hk).trans (hbound.trans hu)))
    exact (Nat.pow_dvd_pow _ hk').trans (pow_dvd_pow_of_dvd hg _)
  exact test_ne hx hd ht

end A211384Base
