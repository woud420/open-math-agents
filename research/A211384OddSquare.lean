import A211384Amplification

/-!
# Exact powers and successor obstructions at odd prime squares

At a prime-power unit step at p², the divisibility p−1 ∣ p²−1
forces the exponent at p to divide the exponent at p². The other
factor p+1 gives a small residue with sign determined by parity.
-/

namespace A211384OddSquare
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1
open A211384Prefix A211384Research

theorem exact_power {p : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p)
    (hn : IsPrimePow (a (p^2))) (hu : a (p^2) = a (p^2-1)+1) :
    ∃ m : ℕ, 2 ≤ m ∧ a (p^2) = (a p)^m := by
  obtain ⟨r,s,hr,hs,he⟩ := (isPrimePow_nat_iff _).mp hn
  obtain ⟨t,_,ht⟩ := (Nat.dvd_prime_pow hr).mp (show a p ∣ r^s by
    rw [he]; exact term_dvd (dvd_pow_self _ (by decide : 2 ≠ 0)))
  have hpp := OMA.A211384.prime_increment p hp3 hp
  have hd : p-1 ∣ p^2-1 := by simpa using Nat.pow_sub_one_dvd_pow_sub_one p (one_dvd 2)
  have hm : r^t-1 ∣ r^s-1 := by
    rw [← ht,he,hpp,hu,Nat.add_sub_cancel,Nat.add_sub_cancel]
    exact term_dvd hd
  have hg := Nat.gcd_eq_left_iff_dvd.mpr hm
  rw [Nat.pow_sub_one_gcd_pow_sub_one] at hg
  have h1 := Nat.one_le_pow t r hr.pos
  have h2 := Nat.one_le_pow (t.gcd s) r hr.pos
  have hdiv := Nat.gcd_eq_left_iff_dvd.mp
    ((Nat.pow_right_injective hr.two_le) (show r^(t.gcd s)=r^t by omega))
  have hlt := A211384Prefix.increasing (show p < p^2 by nlinarith)
  rw [ht,← he] at hlt
  have hts := (Nat.pow_lt_pow_iff_right hr.one_lt).mp hlt
  obtain ⟨m,hm⟩ := hdiv
  refine ⟨m,?_,by rw [← he,ht,← pow_mul,hm]⟩
  by_contra! h
  have := Nat.mul_le_mul_left t (show m≤1 by omega)
  rw [mul_one] at this
  omega

theorem signed {p m : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p) (hm : 2 ≤ m)
    (h : a (p^2) = (a p)^m) (hu : a (p^2) = a (p^2-1)+1) :
    let D := a (p+1)-a p
    2 ≤ D ∧ a p < D^m ∧
    (Even m → a (p+1) ∣ D^m-1) ∧ (Odd m → a (p+1) ∣ D^m+1) := by
  let D := a (p+1)-a p
  have hi := increasing (show p < p+1 by omega)
  have ho : 2 ∣ p+1 := by obtain ⟨i,hi'⟩ := hp.odd_of_ne_two (by omega); omega
  have he := OMA.A211384.even_after_prime (p+1) (by omega) ho (by simpa using hp)
  rw [Nat.add_sub_cancel] at he
  have hd : 2 ≤ D := by unfold D; omega
  have hx : a p + D = a (p+1) := by unfold D; omega
  have hfac : p+1 ∣ p^2-1 := by
    refine ⟨p-1,?_⟩
    rw [Nat.mul_sub,mul_one,add_mul,one_mul,sq]
    omega
  have hpow : (a p : ZMod (a (p+1)))^m = 1 := by
    have hv : 1 ≡ (a p)^m [MOD a (p+1)] :=
      (Nat.modEq_iff_dvd' (by omega : 1 ≤ (a p)^m)).mpr
        (by rw [← h,hu,Nat.add_sub_cancel]; exact term_dvd hfac)
    simpa using ((ZMod.natCast_eq_natCast_iff _ _ _).mpr hv).symm
  have hx' : (a p : ZMod (a (p+1))) = -(D : ZMod (a (p+1))) := by
    apply eq_neg_of_add_eq_zero_left
    rw [← Nat.cast_add,hx]
    exact (ZMod.natCast_eq_zero_iff ..).mpr dvd_rfl
  rw [hx'] at hpow
  have hd1 : 1 < D^m := one_lt_pow₀ (by omega) (by omega)
  have hev (h' : Even m) : a (p+1) ∣ D^m-1 := by
    rw [h'.neg_pow] at hpow
    apply (Nat.modEq_iff_dvd' hd1.le).mp
    apply (ZMod.natCast_eq_natCast_iff ..).mp
    simpa using hpow.symm
  have hod (h' : Odd m) : a (p+1) ∣ D^m+1 := by
    rw [h'.neg_pow] at hpow
    apply (ZMod.natCast_eq_zero_iff ..).mp
    rw [Nat.cast_add,Nat.cast_one,← hpow]
    simp
  refine ⟨hd,?_,hev,hod⟩
  change a p < D^m
  rcases Nat.even_or_odd m with h'|h'
  · have := Nat.le_of_dvd (by omega) (hev h')
    omega
  · have := Nat.le_of_dvd (by omega) (hod h')
    omega

theorem window {p k : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p)
    (hn : IsPrimePow (a (p^2))) (hu : a (p^2) = a (p^2-1)+1)
    (hk : (modulus (p+1))^k ≤ a p) :
    (a p)^(k+1) ≤ a (p^2) := by
  obtain ⟨m,hm,he⟩ := exact_power hp hp3 hn hu
  have hd := (signed hp hp3 hm he hu).2.1
  have hs := step_bound (p+1) (by omega)
  rw [Nat.add_sub_cancel] at hs
  have hh := Nat.pow_le_pow_left (show a (p+1)-a p ≤ modulus (p+1) by omega) m
  have hlt := (hd.trans_le hh)
  have hkm : k < m := by
    by_contra! hmk
    have hp' := Nat.pos_of_ne_zero (show modulus (p+1) ≠ 0 by
      have := increasing (show p < p+1 by omega)
      omega)
    exact hlt.not_ge ((Nat.pow_le_pow_right hp' hmk).trans hk)
  rw [he]
  exact Nat.pow_le_pow_right (positive _ hp.pos) hkm

end A211384OddSquare
