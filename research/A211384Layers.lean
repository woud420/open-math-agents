import A211384Mixed
import A211384Floor
import A211384Quarter

/-!
# Prime-power congruences for A211384

If x divides 4^j - 1, the sum of φ(d) over d dividing x counts x.
Passing from j to j/r removes only terms whose orders contain the
full r-part of j. This handles repeated factors of x without requiring
any coprimality between the two factors of 4^j - 1.
-/

namespace A211384Layers
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 Finset

private theorem full_power {r e j t : ℕ} (hr : r.Prime) (he : r^e ∣ j)
    (ht : t ∣ j) (hnt : ¬ t ∣ j / r) : r^e ∣ t := by
  obtain ⟨k, rfl⟩ := ht
  have hk : ¬ r ∣ k := by
    rintro ⟨s, rfl⟩
    rw [mul_left_comm, Nat.mul_div_cancel_left _ hr.pos] at hnt
    exact hnt (dvd_mul_right ..)
  exact (hr.coprime_iff_not_dvd.mpr hk).pow_left e |>.dvd_of_dvd_mul_right he

private theorem order_iff {d j : ℕ} :
    orderOf (4 : ZMod d) ∣ j ↔ d ∣ 4^j - 1 := by
  rw [orderOf_dvd_iff_pow_eq_one, ← Nat.modEq_iff_dvd' (Nat.one_le_pow j 4 (by decide)),
    ← ZMod.natCast_eq_natCast_iff]
  simp [eq_comm]

theorem layer {r e j x : ℕ} (hr : r.Prime) (he : r^e ∣ j)
    (hj : 0 < j) (hx : x ∣ 4^j - 1) :
    x.gcd (4^(j / r) - 1) ≡ x [MOD r^e] := by
  let g := x.gcd (4^(j / r) - 1)
  have hx0 : 0 < x := Nat.pos_of_dvd_of_pos hx
    (Nat.sub_pos_of_lt (one_lt_pow₀ (by decide) hj.ne'))
  have hg : 0 < g := Nat.gcd_pos_of_pos_left _ hx0
  have hsub := Nat.divisors_subset_of_dvd hx0.ne' (show g ∣ x from Nat.gcd_dvd_left ..)
  have hsum : r^e ∣ ∑ d ∈ x.divisors \ g.divisors, Nat.totient d := by
    apply dvd_sum
    intro d hd
    obtain ⟨hdx, hdg⟩ := mem_sdiff.mp hd
    have hd' := (Nat.mem_divisors.mp hdx).1
    have hdd := hd'.trans hx
    have hc : Nat.Coprime 4 d := by
      apply (Nat.coprime_pow_left_iff hj 4 d).mp
      exact ((Nat.coprime_self_sub_right
        (Nat.one_le_pow j 4 (by decide))).mpr (Nat.coprime_one_right _)).of_dvd_right hdd
    have ht : orderOf (4 : ZMod d) ∣ Nat.totient d := by
      apply order_iff.mpr
      exact (Nat.modEq_iff_dvd' (Nat.one_le_pow _ _ (by decide))).mp
        (Nat.ModEq.pow_totient hc).symm
    refine dvd_trans (full_power hr he (order_iff.mpr hdd) ?_) ht
    intro ho
    exact hdg (Nat.mem_divisors.mpr ⟨Nat.dvd_gcd hd' (order_iff.mp ho), hg.ne'⟩)
  have h := (Nat.modEq_zero_iff_dvd.mpr hsum).add_right
    (∑ d ∈ g.divisors, Nat.totient d)
  rw [sum_sdiff hsub, Nat.sum_totient, Nat.sum_totient, zero_add] at h
  exact h.symm

/-- Exponent and order restrictions that use only terms before p. -/
theorem candidate {p j : ℕ} (hp : p.Prime) (hr : p % 12 = 11) (he : a p = 4^j) :
    230 ≤ j ∧ (792*j - 14000)^4 ≤ p^5 ∧ (731*j)^4 ≤ p^5 ∧
    ∀ d x : ℕ, d ∣ p-1 → x ∣ a d →
      (731 * orderOf (4 : ZMod x))^4 ≤ p^5 ∧
      ∀ r e : ℕ, r.Prime → r^e ∣ j → x.gcd (4^(j/r)-1) ≡ x [MOD r^e] := by
  have hj := A211384Floor.exponent hp hr he
  have hh := (A211384Quarter.exponent_bound he).resolve_right (by omega)
  have hu : (792*j - 14000)^4 ≤ p^5 := by
    have h0 : 14000 ≤ 792*j := by omega
    exact_mod_cast hh
  have hu' := (Nat.pow_le_pow_left (show 731*j ≤ 792*j-14000 by omega) 4).trans hu
  refine ⟨hj, hu, hu', ?_⟩
  intro d x hd hx
  have hv : x ∣ 4^j-1 := by
    rw [← he, OMA.A211384.prime_increment p (by omega) hp, Nat.add_sub_cancel]
    exact hx.trans (term_dvd hd)
  have ht := Nat.le_of_dvd (by omega : 0 < j) (order_iff.mpr hv)
  exact ⟨(Nat.pow_le_pow_left (Nat.mul_le_mul_left _ ht) 4).trans hu',
    fun _ _ hq hq' => layer hq hq' (by omega) hv⟩

/-- When b is prime the previous term is constrained by each layer.
The second congruence fixes the cofactor k modulo the same power. -/
theorem pair {p b j k r e : ℕ} (hp : p.Prime) (hb : b.Prime) (hb3 : 3 ≤ b)
    (he : p = 2*b+1) (hj : a p = 4^j) (hk : a (p-1) = k*a b)
    (hr : r.Prime) (hd : r^e ∣ j) :
    let g := (a b).gcd (4^(j/r)-1)
    g ≡ a (b-1)+1 [MOD r^e] ∧ k*g+1 ≡ 4^(j/r) [MOD r^e] := by
  have hp3 : 3 ≤ p := by omega
  have ht : 0 < j := by
    have hi : p ≤ a p := A211384Prefix.increasing.id_le p
    by_contra! h
    rw [show j=0 by omega, pow_zero] at hj
    omega
  have hu : 4^j = k*a b+1 := by rw [← hj,OMA.A211384.prime_increment p hp3 hp,hk]
  have hx : a b ∣ 4^j - 1 := by rw [hu,Nat.add_sub_cancel]; exact dvd_mul_left ..
  have hg := layer hr hd ht hx
  have hs := layer hr hd ht (dvd_refl (4^j-1))
  by_cases he0 : e = 0
  · simp [he0, Nat.ModEq, Nat.mod_one]
  have hrd := (dvd_pow_self _ he0).trans hd
  have ht' : j / r ∣ j := Nat.div_dvd_of_dvd hrd
  rw [Nat.gcd_comm, Nat.gcd_eq_left_iff_dvd.mpr (Nat.pow_sub_one_dvd_pow_sub_one 4 ht')] at hs
  have h4 := hs.add_right 1
  rw [Nat.sub_add_cancel (Nat.one_le_pow _ _ (by decide)),
    Nat.sub_add_cancel (Nat.one_le_pow _ _ (by decide)), hu] at h4
  refine ⟨?_, ((hg.mul_left k).add_right 1).trans h4.symm⟩
  rwa [← OMA.A211384.prime_increment b hb3 hb]

/-- At a prime exponent the new congruence simplifies to k ≡ 3 mod j.
All three factors 3, j and 2 can be retained in the modulus. -/
theorem prime_cofactor {p b j k : ℕ} (hp : p.Prime) (hb : b.Prime) (hb3 : 3 ≤ b)
    (he : p = 2*b+1) (hj : a p = 4^j) (hk : a (p-1) = k*a b)
    (hj' : j.Prime) (hj5 : 5 ≤ j) :
    j ∣ a (b-1) ∧ k ≡ 3 [MOD 6*j] ∧ (k = 3 ∨ 6*j+3 ≤ k) := by
  have hu := OMA.A211384.prime_increment b hb3 hb
  have h2 : 2 ∣ b-1 := by obtain ⟨t,ht⟩ := hb.odd_of_ne_two (by omega); omega
  have h3 := (show 3 ∣ a 2 by decide).trans (term_dvd h2)
  have hc := (Nat.prime_three.coprime_iff_not_dvd.mpr
    (show ¬ 3 ∣ a b by omega)).symm
  have h := pair hp hb hb3 he hj hk hj' (show j^1 ∣ j by simp)
  rw [Nat.div_self hj'.pos, pow_one, pow_one, show 4-1=3 by decide, hc.gcd_eq_one] at h
  simp only [Nat.mul_one] at h
  have hprev := (Nat.modEq_iff_dvd' (by omega : 1 ≤ a (b-1)+1)).mp h.1
  rw [Nat.add_sub_cancel] at hprev
  have hm := Nat.ModEq.add_right_cancel (Nat.ModEq.refl 1)
    (show k+1 ≡ 3+1 [MOD j] from h.2)
  have hprod : k*a b+1 = 4^j := by rw [← hk,← OMA.A211384.prime_increment p (by omega) hp,hj]
  have h3k : 3 ∣ k := by
    have hx := (show 3 ∣ a 2 by decide).trans (term_dvd (show 2 ∣ p-1 by omega))
    rw [hk] at hx
    exact hc.symm.dvd_of_dvd_mul_right hx
  have hk2 : ¬ 2 ∣ k := by
    intro ht
    have := dvd_mul_of_dvd_left ht (a b)
    have := (show 2 ∣ 4 by decide).trans (dvd_pow_self _ hj'.ne_zero)
    omega
  have hc6 : Nat.Coprime 6 j := by
    apply Nat.Coprime.symm
    exact hj'.coprime_iff_not_dvd.mpr (by
      rw [show 6=2*3 by decide,hj'.dvd_mul]
      simp only [Nat.prime_dvd_prime_iff_eq hj' Nat.prime_two,
        Nat.prime_dvd_prime_iff_eq hj' Nat.prime_three]
      omega)
  have hm6 := (Nat.modEq_and_modEq_iff_modEq_mul hc6).mp
    ⟨show k ≡ 3 [MOD 6] by unfold Nat.ModEq; omega, hm⟩
  refine ⟨hprev,hm6,?_⟩
  by_cases hk3 : k = 3
  · exact Or.inl hk3
  exact Or.inr (by by_contra! hlt; have := hm6.le_of_lt_add (by omega); omega)

end A211384Layers
