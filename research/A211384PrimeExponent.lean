import OMAReductions.R_oeis_a211384_R1_H1_R1
import Mathlib

/-!
# Earlier terms restricting powers of four at prime indices of A211384

The sequence and recurrence come from Left to Solve at revision
399367a70921e6fe29da1977f4b5a033a50376c0. The prime-power condition
in no_prime_power is on the exponent j in a(p) = 4^j.
-/

namespace A211384PrimeExponent
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1

/-- A divisor of 4^(r^k*s)-1 avoiding 4^s-1 has all its prime factors
congruent to one modulo r. This congruence survives multiplication. -/
theorem forced_residue {r k s x : ℕ} (hr : r.Prime) (hs : 0 < s)
    (hd : x ∣ 4^(r^k*s)-1) (hc : Nat.Coprime x (4^s-1)) : 1 ≡ x [MOD r] := by
  induction x using Nat.recOnMul with
  | zero =>
    have ht : 1 < (4:ℕ)^(r^k*s) := one_lt_pow₀ (by decide) (Nat.mul_pos (pow_pos hr.pos _) hs).ne'
    rw [zero_dvd_iff] at hd
    omega
  | one => exact Nat.ModEq.refl _
  | mul a b ha hb =>
    have h1 := ha ((dvd_mul_right a b).trans hd) (hc.of_dvd_left (dvd_mul_right a b))
    have h2 := hb ((dvd_mul_left b a).trans hd) (hc.of_dvd_left (dvd_mul_left b a))
    simpa using h1.mul h2
  | prime q hq =>
    have : Fact q.Prime := ⟨hq⟩
    let y := (4 : ZMod q)^s
    have he : y^(r^k) = 1 := by
      have heq : 1 ≡ 4^(r^k*s) [MOD q] :=
        (Nat.modEq_iff_dvd' (Nat.one_le_pow _ _ (by decide))).mpr hd
      unfold y
      rw [← pow_mul, Nat.mul_comm s]
      simpa using ((ZMod.natCast_eq_natCast_iff 1 (4^(r^k*s)) q).mpr heq).symm
    have hy : y ≠ 1 := by
      intro hy'
      have heq : 1 ≡ 4^s [MOD q] := by
        apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
        simpa [y] using hy'.symm
      have hd' := (Nat.modEq_iff_dvd' (Nat.one_le_pow _ _ (by decide))).mp heq
      exact (hq.coprime_iff_not_dvd.mp hc) hd'
    have hy0 : y ≠ 0 := by
      intro hz
      rw [hz,zero_pow (pow_pos hr.pos k).ne'] at he
      exact zero_ne_one he
    have ho := orderOf_dvd_iff_pow_eq_one.mpr he
    obtain ⟨u,_,hu⟩ := (Nat.dvd_prime_pow hr).mp ho
    have hu0 : u ≠ 0 := by
      rintro rfl
      exact hy (orderOf_eq_one_iff.mp (by simpa using hu))
    apply (Nat.modEq_iff_dvd' hq.one_lt.le).mpr
    have hq' := orderOf_dvd_iff_pow_eq_one.mpr (ZMod.pow_card_sub_one_eq_one hy0)
    rw [hu] at hq'
    exact (dvd_pow_self r hu0).trans hq'

/-- Each divisor of a term at a prime d dividing p-1 is 1 modulo r.
The only possible exception in the order argument is the factor 3,
which cannot occur because a(d) follows a multiple of a(2) = 3. -/
theorem divisor_residue {p d r k x : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p)
    (hd : d.Prime) (hd3 : 3 ≤ d) (hdp : d ∣ p-1) (hr : r.Prime)
    (hj : a p = 4^(r^k)) (hx : x ∣ a d) : 1 ≡ x [MOD r] := by
  have hu := OMA.A211384.prime_increment d hd3 hd
  have hd2 : 2 ∣ d-1 := by
    obtain ⟨u,h⟩ := hd.odd_of_ne_two (by omega)
    omega
  have ha3 : 3 ∣ a (d-1) := (show 3 ∣ a 2 by decide).trans (term_dvd hd2)
  have hc : Nat.Coprime (a d) 3 :=
    (Nat.prime_three.coprime_iff_not_dvd.mpr (by omega)).symm
  apply forced_residue (k:=k) (s:=1) hr (by decide) _ (hc.of_dvd_left hx)
  rw [Nat.mul_one,← hj,OMA.A211384.prime_increment p hp3 hp,Nat.add_sub_cancel]
  exact hx.trans (term_dvd hdp)

/-- The base divides every such preceding term, regardless of k. -/
theorem preceding {p d r k : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p)
    (hd : d.Prime) (hd3 : 3 ≤ d) (hdp : d ∣ p-1) (hr : r.Prime)
    (hj : a p = 4^(r^k)) : r ∣ a (d-1) := by
  have hm := divisor_residue hp hp3 hd hd3 hdp hr hj dvd_rfl
  rw [OMA.A211384.prime_increment d hd3 hd] at hm
  simpa using (Nat.modEq_iff_dvd' (by omega : 1 ≤ a (d-1)+1)).mp hm

theorem prime_half {p b r k : ℕ} (hp : p.Prime) (hb : b.Prime) (hb3 : 3 ≤ b)
    (he : p = 2*b+1) (hr : r.Prime) (hj : a p = 4^(r^k)) :
    r ∣ a (b-1) :=
  preceding hp (by omega) hb hb3 ⟨2,by omega⟩ hr hj

/-- For an odd prime-power exponent all the predecessors of these divisors
must share an odd prime factor. In particular gcd two suffices for exclusion. -/
theorem exclude_pair {p d e x y : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p)
    (hd : d.Prime) (hd3 : 3 ≤ d) (hdp : d ∣ p-1)
    (he : e.Prime) (he3 : 3 ≤ e) (hep : e ∣ p-1)
    (hx : x ∣ a d) (hy : y ∣ a e) (hx1 : 1 ≤ x) (hy1 : 1 ≤ y)
    (hc : Nat.gcd (x-1) (y-1) ∣ 2) (j : ℕ) (hj : IsPrimePow j)
    (ho : ¬ 2 ∣ j) : a p ≠ 4^j := by
  obtain ⟨r,k,hr,hk,rfl⟩ := (isPrimePow_nat_iff _).mp hj
  intro h
  have hd' := (Nat.modEq_iff_dvd' hx1).mp (divisor_residue hp hp3 hd hd3 hdp hr h hx)
  have he' := (Nat.modEq_iff_dvd' hy1).mp (divisor_residue hp hp3 he he3 hep hr h hy)
  have ht := (Nat.dvd_gcd hd' he').trans hc
  have heq := (Nat.dvd_prime Nat.prime_two).mp ht
  have hr2 : r = 2 := heq.resolve_left hr.ne_one
  exact ho (hr2 ▸ dvd_pow_self r hk.ne')


/-- An exact period certificate for a divisor of any earlier term. -/
theorem period {p d x t j : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p)
    (hd : d ∣ p-1) (hx : x ∣ a d) (ht : 0 < t)
    (h1 : 4^t ≡ 1 [MOD x])
    (h2 : ∀ i : Fin t, 4^i.val ≡ 1 [MOD x] → i.val = 0)
    (hj : a p = 4^j) : t ∣ j := by
  have h : 4^j ≡ 1 [MOD x] := by
    symm
    apply (Nat.modEq_iff_dvd' (Nat.one_le_pow _ _ (by decide))).mpr
    rw [← hj,OMA.A211384.prime_increment p hp3 hp,Nat.add_sub_cancel]
    exact hx.trans (term_dvd hd)
  have he : 4^j ≡ 4^(j%t) [MOD x] := by
    calc
      _ = 4^(t*(j/t)+j%t) := by rw [Nat.div_add_mod]
      _ = (4^t)^(j/t)*4^(j%t) := by rw [pow_add,pow_mul]
      _ ≡ 1^(j/t)*4^(j%t) [MOD x] := (h1.pow _).mul_right _
      _ = _ := by simp
  exact Nat.dvd_of_mod_eq_zero (h2 ⟨j%t,Nat.mod_lt _ ht⟩ (he.symm.trans h))

/-- Divisibility by 13 already forces three distinct prime factors of j
because the term at twice 13 has order 30. -/
theorem thirty {p j : ℕ} (hp : p.Prime) (hd : 13 ∣ p-1) (hj : a p = 4^j) :
    30 ∣ j := by
  have hp2 := hp.two_le
  have hp3 : 3 ≤ p := by omega
  obtain ⟨k,hk⟩ := hp.odd_of_ne_two (by omega)
  have hd' : 26 ∣ p-1 := by omega
  have hx : 225 ∣ a 26 := by decide +kernel
  exact period hp hp3 hd' hx (by decide) (by decide) (by decide) hj

set_option maxRecDepth 54000
set_option maxHeartbeats 3500000
set_option exponentiation.threshold 1000

theorem period_41 {p j : ℕ} (hp : p.Prime) (hd : 41 ∣ p-1) (hj : a p = 4^j) :
    441 ∣ j := by
  have hp2 := hp.two_le
  have hp3 : 3 ≤ p := by omega
  have hx : 883 ∣ a 41 := by decide +kernel
  exact period hp hp3 hd hx (by decide) (by decide +kernel) (by decide +kernel) hj

theorem period_43 {p j : ℕ} (hp : p.Prime) (hd : 43 ∣ p-1) (hj : a p = 4^j) :
    117 ∣ j := by
  have hp2 := hp.two_le
  have hp3 : 3 ≤ p := by omega
  have hx : 937 ∣ a 43 := by decide +kernel
  exact period hp hp3 hd hx (by decide) (by decide +kernel) (by decide +kernel) hj

theorem period_47 {p j : ℕ} (hp : p.Prime) (hd : 47 ∣ p-1) (hj : a p = 4^j) :
    714 ∣ j := by
  have hp2 := hp.two_le
  have hp3 : 3 ≤ p := by omega
  obtain ⟨k,hk⟩ := hp.odd_of_ne_two (by omega)
  have hd' : 94 ∣ p-1 := by omega
  have hx : 25095 ∣ a 94 := by decide +kernel
  exact period hp hp3 hd' hx (by decide) (by decide +kernel) (by decide +kernel) hj

theorem period_53 {p j : ℕ} (hp : p.Prime) (hd : 53 ∣ p-1) (hj : a p = 4^j) :
    225 ∣ j := by
  have hp2 := hp.two_le
  have hp3 : 3 ≤ p := by omega
  obtain ⟨k,hk⟩ := hp.odd_of_ne_two (by omega)
  have hd' : 106 ∣ p-1 := by omega
  have hx : 48627 ∣ a 106 := by decide +kernel
  exact period hp hp3 hd' hx (by decide) (by decide +kernel) (by decide +kernel) hj

/-- At each of these five progressions a power of four would need an
exponent with at least two distinct prime factors. -/
theorem no_prime_power {p j : ℕ} (hp : p.Prime)
    (hd : 13 ∣ p-1 ∨ 41 ∣ p-1 ∨ 43 ∣ p-1 ∨ 47 ∣ p-1 ∨ 53 ∣ p-1)
    (hj : IsPrimePow j) : a p ≠ 4^j := by
  intro he
  have bad (x y : ℕ) (hx : x.Prime) (hy : y.Prime) (hne : x ≠ y)
      (h : x*y ∣ j) : False := by
    have hd1 := (dvd_mul_right x y).trans h
    have hd2 := (dvd_mul_left y x).trans h
    obtain ⟨r,k,hr,_,rfl⟩ := (isPrimePow_nat_iff _).mp hj
    have hx' := ((Nat.dvd_prime hr).mp (hx.dvd_of_dvd_pow hd1)).resolve_left hx.ne_one
    have hy' := ((Nat.dvd_prime hr).mp (hy.dvd_of_dvd_pow hd2)).resolve_left hy.ne_one
    exact hne (hx'.trans hy'.symm)
  rcases hd with h|h|h|h|h
  · exact bad 2 3 (by decide) (by decide) (by decide)
      ((by decide : 2*3 ∣ 30).trans (thirty hp h he))
  · exact bad 3 7 (by decide) (by decide) (by decide)
      ((by decide : 3*7 ∣ 441).trans (period_41 hp h he))
  · exact bad 3 13 (by decide) (by decide) (by decide)
      ((by decide : 3*13 ∣ 117).trans (period_43 hp h he))
  · exact bad 2 17 (by decide) (by decide) (by decide)
      ((by decide : 2*17 ∣ 714).trans (period_47 hp h he))
  · exact bad 3 5 (by decide) (by decide) (by decide)
      ((by decide : 3*5 ∣ 225).trans (period_53 hp h he))

end A211384PrimeExponent
