import A211384FirstRatio

namespace A211384Gain
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1
open A211384Prefix A211384Research

/-- A common divisor of the two predecessor indices amplifies
the strict product gap at a unit step. -/
theorem amplify {p q d : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hp5 : 5 ≤ p) (hpq : p < q) (hpd : d ∣ p-1) (hqd : d ∣ q-1)
    (hne : a (p*q) = a (p*q-1)+1) (h : a p*a q < a (p*q))
    (hd : a p*a q ∣ a (p*q)) :
    (a d+1)*(a p*a q) ≤ a (p*q) := by
  have hi : p ≡ 1 [MOD d] := ((Nat.modEq_iff_dvd' hp.one_lt.le).mpr hpd).symm
  have hj : q ≡ 1 [MOD d] := ((Nat.modEq_iff_dvd' hq.one_lt.le).mpr hqd).symm
  have hn : d ∣ p*q-1 := (Nat.modEq_iff_dvd'
    (by simpa using Nat.mul_le_mul hp.one_lt.le hq.one_lt.le : 1 ≤ p*q)).mp
    (by simpa using (hi.mul hj).symm)
  have m (i : ℕ) (hi' : d ∣ i-1) (he : a i = a (i-1)+1) : 1 ≡ a i [MOD a d] :=
    (Nat.modEq_iff_dvd' (by omega : 1 ≤ a i)).mpr
      (by rw [he,Nat.add_sub_cancel]; exact term_dvd hi')
  have hu := m p hpd (OMA.A211384.prime_increment p (by omega) hp)
  have hv := m q hqd (OMA.A211384.prime_increment q (by omega) hq)
  have hw := m (p*q) hn hne
  obtain ⟨r,hr⟩ := hd
  rw [hr,mul_comm _ r] at h hw ⊢
  have hr1 := Nat.lt_of_mul_lt_mul_right
    (show 1*(a p*a q)<r*(a p*a q) from (one_mul _).trans_lt h)
  have hh : 1 ≡ r [MOD a d] := hw.trans
    (by simpa using (Nat.ModEq.refl r).mul (hu.mul hv).symm)
  have hr2 := Nat.le_of_dvd (show 0 < r-1 by omega) ((Nat.modEq_iff_dvd' hr1.le).mp hh)
  exact Nat.mul_le_mul_right _ (by omega)

theorem strict {p q d : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hp5 : 5 ≤ p) (hpq : p < q) (hu : p ≤ 2435) (hpd : d ∣ p-1) (hqd : d ∣ q-1)
    (hne : a (p*q) = a (p*q-1)+1) (h : IsPrimePow (a (p*q))) :
    (a d+1)*(a p*a q) ≤ a (p*q) := by
  have hp' := dvd_mul_right p q
  have hq' := dvd_mul_left q p
  have hs := A211384FirstRatio.strict h hp hq hp' hq' hpq hp5 hu
  refine amplify hp hq hp5 hpq hpd hqd hne hs ?_
  obtain ⟨r,k,hr,_,he⟩ := (isPrimePow_nat_iff _).mp h
  obtain ⟨u,_,hu'⟩ := (Nat.dvd_prime_pow hr).mp
    (show a p ∣ r^k by rw [he]; exact term_dvd hp')
  obtain ⟨v,_,hv'⟩ := (Nat.dvd_prime_pow hr).mp
    (show a q ∣ r^k by rw [he]; exact term_dvd hq')
  rw [hu',hv',← he,← pow_add] at hs ⊢
  exact pow_dvd_pow r ((Nat.pow_lt_pow_iff_right hr.one_lt).mp hs).le

end A211384Gain
