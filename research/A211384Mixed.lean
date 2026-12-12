import A211384PrimeExponent

/-!
# Removing a prime power from a candidate exponent of A211384

For x dividing 4^j-1 and j = r^k*s, the part of x already in 4^s-1
determines x modulo r. The geometric sum accounts for any overlap
between the removed and remaining factors, including repeated primes.
-/

namespace A211384Mixed
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 Finset

private theorem quotient_dvd {x y m : ℕ} (hy : 1 < y) (hd : x ∣ y^m-1) :
    x / x.gcd (y-1) ∣ ∑ i ∈ range m, y^i := by
  have he := geom_sum_mul_add (y-1) m
  rw [Nat.sub_add_cancel hy.le] at he
  have h : x ∣ (y-1) * ∑ i ∈ range m, y^i := by
    rw [mul_comm,Nat.eq_sub_of_add_eq he]
    exact hd
  have hg := Nat.gcd_pos_of_pos_right x (show 0 < y-1 by omega)
  apply (Nat.coprime_div_gcd_div_gcd hg).dvd_of_dvd_mul_left
  apply Nat.dvd_of_mul_dvd_mul_left hg
  rwa [← mul_assoc, Nat.mul_div_cancel' (Nat.gcd_dvd_left ..),
    Nat.mul_div_cancel' (Nat.gcd_dvd_right ..)]

private theorem overlap {r k y q : ℕ} (hr : r.Prime) (hq : q.Prime) (hy : 1 < y)
    (hd : q ∣ ∑ i ∈ range (r^k), y^i) (hm : q ∣ y-1) : q = r := by
  have h : 1 ≡ y [MOD q] := (Nat.modEq_iff_dvd' hy.le).mpr hm
  have hs : ∑ _i ∈ range (r^k), (1:ℕ) ≡ ∑ i ∈ range (r^k), y^i [MOD q] :=
    Nat.ModEq.sum (fun i _ => by simpa using h.pow i)
  have hd' : r^k ≡ 0 [MOD q] := by
    simpa using hs.trans (Nat.modEq_zero_iff_dvd.mpr hd)
  exact (Nat.prime_dvd_prime_iff_eq hq hr).mp
    (hq.dvd_of_dvd_pow (Nat.modEq_zero_iff_dvd.mp hd'))

theorem residue {r k s x : ℕ} (hr : r.Prime) (hs : 0 < s)
    (hd : x ∣ 4^(r^k*s)-1) : x.gcd (4^s-1) ≡ x [MOD r] := by
  have h4 : 1 < (4:ℕ)^s := one_lt_pow₀ (by decide) hs.ne'
  by_cases h : r ∣ x.gcd (4^s-1)
  · exact (Nat.modEq_zero_iff_dvd.mpr h).trans
      (Nat.modEq_zero_iff_dvd.mpr (h.trans (Nat.gcd_dvd_left ..))).symm
  have hd' := (Nat.div_dvd_of_dvd (Nat.gcd_dvd_left x (4^s-1)))
  have hc : (x / x.gcd (4^s-1)).Coprime (4^s-1) := by
    apply Nat.coprime_of_dvd'
    intro q hq hqx hqy
    have ht : x ∣ (4^s)^(r^k)-1 := by rw [← pow_mul,mul_comm]; exact hd
    have he := overlap hr hq h4 (hqx.trans (quotient_dvd h4 ht)) hqy
    exact (h (he ▸ Nat.dvd_gcd (hqx.trans hd') hqy)).elim
  have hf := A211384PrimeExponent.forced_residue hr hs (hd'.trans hd) hc
  simpa only [mul_one,Nat.mul_div_cancel' (Nat.gcd_dvd_left ..)] using
    hf.mul_left (x.gcd (4^s-1))

/-- If r is the only possible prime factor of the order outside B,
the order divides r^N * B^N. N only needs to bound the bit length of x. -/
private theorem absorb {m r B N : ℕ} (hm : 0 < m) (hb : m ≤ 2^N)
    (h : ∀ q : ℕ, q.Prime → q ∣ m → q = r ∨ q ∣ B) : m ∣ r^N*B^N := by
  rw [← mul_pow]
  apply (Nat.dvd_iff_prime_pow_dvd_dvd _ _).mpr
  intro q k hq hk
  by_cases h0 : k = 0
  · simp [h0]
  have hq' : q ∣ r*B :=
    hq.dvd_mul.mpr ((h q hq ((dvd_pow_self q h0).trans hk)).imp_left dvd_of_eq)
  have hle := (Nat.pow_le_pow_iff_right (by decide : 1 < (2:ℕ))).mp
    ((Nat.pow_le_pow_left hq.two_le k).trans ((Nat.le_of_dvd hm hk).trans hb))
  exact (Nat.pow_dvd_pow _ hle).trans (pow_dvd_pow_of_dvd hq' _)

def obstruction (x y B N : ℕ) : ℕ :=
  B * Nat.gcd (x - x.gcd (4^(B^N)-1)) (y - y.gcd (4^(B^N)-1))

/-- The two primes divide the actual order, so the conclusion holds for
every positive multiple of the order, with no upper bound on the exponent. -/
theorem two_outside {x y B N u v : ℕ} (hx : 1 < x) (hy : y ∣ x)
    (hB : 0 < B) (hn : x ≤ 2^N) (hm : 0 < orderOf (4:ZMod x))
    (hs : obstruction x y B N ∣ u*v) (hu : B ∣ u) (hv : B ∣ v)
    (ht : ¬ orderOf (4:ZMod x) ∣ u^N) (ht' : ¬ orderOf (4:ZMod x) ∣ v^N) :
    ∃ r q : ℕ, r.Prime ∧ q.Prime ∧ r ≠ q ∧ ¬ r ∣ B ∧ ¬ q ∣ B ∧
      r ∣ orderOf (4:ZMod x) ∧ q ∣ orderOf (4:ZMod x) := by
  have : NeZero x := ⟨by omega⟩
  let m := orderOf (4:ZMod x)
  have hmax : m ≤ 2^N :=
    (show m ≤ x by simpa only [ZMod.card] using
      (orderOf_le_card_univ (x:=(4:ZMod x)))).trans hn
  have outside (g : ℕ) (hg : ¬ m ∣ g^N) : ∃ r : ℕ, r.Prime ∧ r ∣ m ∧ ¬ r ∣ g := by
    by_contra! h
    apply hg
    simpa using absorb (r:=1) hm hmax (B:=g) (fun q hq hd => Or.inr (h _ hq hd))
  obtain ⟨r,hr,hrm,hru⟩ := outside u ht
  obtain ⟨t,htp,htm,htv⟩ := outside v ht'
  have hrB : ¬ r ∣ B := fun h => hru (h.trans hu)
  have htB : ¬ t ∣ B := fun h => htv (h.trans hv)
  by_contra! h
  have hro : ¬ r ∣ obstruction x y B N := by
    intro hd
    have he : r = t := by by_contra hne; exact h r t hr htp hne hrB htB hrm htm
    exact htv (he ▸ (hr.dvd_mul.mp (hd.trans hs)).resolve_left hru)
  have hd := absorb (r:=r) hm hmax (B:=B) (fun q hq hd => by
    by_cases he : q = r
    · exact Or.inl he
    exact Or.inr (by by_contra hqB; exact h r q hr hq (Ne.symm he) hrB hqB hrm hd))
  have hpow : (4:ZMod x)^(r^N*B^N) = 1 := orderOf_dvd_iff_pow_eq_one.mp hd
  have he : 1 ≡ 4^(r^N*B^N) [MOD x] := by
    rw [← ZMod.natCast_eq_natCast_iff, Nat.cast_one,Nat.cast_pow,Nat.cast_ofNat,hpow]
  have hx' := (Nat.modEq_iff_dvd' (Nat.one_le_pow _ _ (by decide))).mp he
  have hdiv (z : ℕ) (hz : 0 < z) (hd : z ∣ x) :
      r ∣ z - z.gcd (4^(B^N)-1) :=
    (Nat.modEq_iff_dvd' (Nat.gcd_le_left _ hz)).mp
      (residue hr (pow_pos hB _) (hd.trans hx'))
  exact hro (dvd_mul_of_dvd_right (Nat.dvd_gcd (hdiv _ (by omega) dvd_rfl)
    (hdiv y (Nat.pos_of_dvd_of_pos hy (by omega)) hy)) _)

end A211384Mixed
