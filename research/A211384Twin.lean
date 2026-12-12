import A211384Primitive

/-!
# Simultaneous order-j and order-2j components of 4^j−1

For odd j the two components multiply to the exact order-j part for
base four. The full-order estimate therefore only incurs one loss,
even when both signs are handled simultaneously.
-/

namespace A211384Twin
open A211384Primitive Polynomial
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1
set_option maxHeartbeats 900000
set_option maxRecDepth 6000

theorem cyclotomic_double {j : ℕ} (ho : Odd j) :
    Φ 4 j = Φ 2 j * Φ 2 (2*j) := by
  have h := congrArg (fun P : ℤ[X] => (eval 2 P).natAbs)
    (cyclotomic_expand_eq_cyclotomic_mul Nat.prime_two
      (by rw [Nat.odd_iff] at ho; omega : ¬ 2 ∣ j) ℤ)
  change (eval 2 ((expand ℤ 2) (cyclotomic j ℤ))).natAbs =
    (eval 2 (cyclotomic (j*2) ℤ * cyclotomic j ℤ)).natAbs at h
  rw [expand_eval,eval_mul,Int.natAbs_mul,mul_comm j 2, mul_comm] at h
  unfold Φ
  norm_num at h ⊢
  exact h

theorem largest_double {j : ℕ} (hj : 1 < j) : largest (2*j) = largest j := by
  obtain ⟨hp,hp',hmax⟩ := largest_spec hj
  obtain ⟨hq,hq',hmax'⟩ := largest_spec (by omega : 1 < 2*j)
  apply le_antisymm _ (hmax' _ hp (hp'.trans (dvd_mul_left ..)))
  rcases hq.dvd_mul.mp hq' with h|h
  · exact (Nat.le_of_dvd (by decide : 0 < 2) h).trans hp.two_le
  · exact hmax _ hq h

theorem split {j : ℕ} (hj : 2 < j) :
    4^j-1 = (2^j-1)*(2^j+1) ∧ (2^j-1).Coprime (2^j+1) := by
  have h1 := Nat.one_lt_two_pow (show j ≠ 0 by omega)
  have h2 := dvd_pow_self 2 (show j ≠ 0 by omega)
  constructor
  · rw [show (4:ℕ)=2^2 by decide,← pow_mul,mul_comm 2 j,pow_mul]
    simpa [mul_comm] using Nat.pow_two_sub_pow_two (2^j) 1
  apply Nat.coprime_of_dvd
  intro l hl hd hd'
  have h := Nat.dvd_sub hd' hd
  rw [show 2^j+1-(2^j-1)=2 by omega] at h
  rw [(Nat.prime_dvd_prime_iff_eq hl Nat.prime_two).mp h] at hd
  omega

theorem factors {j : ℕ} (hj : 2 < j) :
    Φ 2 j ∣ 2^j-1 ∧ Φ 2 (2*j) ∣ 2^j+1 := by
  refine ⟨divides (by decide) (by omega),?_⟩
  have h := cyclotomic_dvd (by decide : 1 < 2) (dvd_mul_left j 2) (by omega)
  rw [show 2^(2*j)-1 = 4^j-1 by rw [pow_mul]; rfl,(split hj).1] at h
  apply Nat.dvd_of_mul_dvd_mul_left _ h
  exact Nat.sub_pos_of_lt (Nat.one_lt_two_pow (by omega))

theorem part_double {j : ℕ} (hj : 2 < j) (ho : Odd j) :
    part 4 j = part 2 j * part 2 (2*j) := by
  have hc := ((split hj).2.of_dvd_left (factors hj).1).of_dvd_right (factors hj).2
  unfold part
  rw [cyclotomic_double ho,largest_double (by omega : 1 < j),
    Nat.div_mul_div_comm (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_left _ _),
    Nat.gcd_comm (_ * _) _,hc.gcd_mul,Nat.gcd_comm (largest j) _,Nat.gcd_comm (largest j) _]

theorem both {j x : ℕ} (hj : 2 < j) (ho : Odd j) (hx : x ∣ 4^j-1) :
    x < 4 * largest j * 4^(j-j.totient) * (x.gcd (part 2 j) * x.gcd (part 2 (2*j))) := by
  have h := part_of_divisor (by decide : 1 < 4) hj hx
  rwa [part_double hj ho,(part_coprime (by decide : 1 < 2) hj
    (by omega : 2 < 2*j) (by omega)).gcd_mul] at h

theorem earlier {n j d : ℕ} (hj : 2 < j) (ho : Odd j)
    (hn : a n = 4^j) (hu : a n = a (n-1)+1) (hd : d ∣ n-1) :
    a d < 4 * largest j * 4^(j-j.totient) *
      ((a d).gcd (part 2 j) * (a d).gcd (part 2 (2*j))) := by
  exact both hj ho (by rw [← hn,hu,Nat.add_sub_cancel]; exact term_dvd hd)

theorem prime_parts {j : ℕ} (hp : j.Prime) (hj : 5 ≤ j) :
    3*(part 2 j * part 2 (2*j)) = 4^j-1 := by
  have h5 : 2 < j := by omega
  have ho := hp.odd_of_ne_two (by omega)
  rw [← part_double h5 ho]
  obtain ⟨hl,hld,_⟩ := largest_spec hp.one_lt
  have heq := (Nat.prime_dvd_prime_iff_eq hl hp).mp hld
  have : Fact j.Prime := ⟨hp⟩
  have hc : 3 * Φ 4 j = 4^j-1 := by
    have h := congrArg (fun P : ℤ[X] => (eval 4 P).natAbs)
      (cyclotomic_prime_mul_X_sub_one ℤ j)
    change (eval 4 (cyclotomic j ℤ * (X-1))).natAbs =
      (eval 4 (X^j-1 : ℤ[X])).natAbs at h
    rw [eval_mul,Int.natAbs_mul,eval_sub,eval_X,eval_one,eval_sub,eval_pow,eval_X,eval_one] at h
    have ht : (4:ℤ)^j-1 = ((4^j-1:ℕ):ℤ) := by
      rw [Nat.cast_sub (Nat.one_le_pow _ _ (by decide)),Nat.cast_pow,Nat.cast_ofNat,Nat.cast_one]
    rw [ht,Int.natAbs_natCast,mul_comm] at h
    unfold Φ
    norm_num at h ⊢
    exact h
  have hcop : (Φ 4 j).Coprime j := by
    apply Nat.Coprime.symm
    apply hp.coprime_iff_not_dvd.mpr
    intro hd
    have h := hd.trans (dvd_mul_left (Φ 4 j) 3)
    rw [hc] at h
    have hu : 1 ≡ 4^j [MOD j] := (Nat.modEq_iff_dvd' (Nat.one_le_pow _ _ (by decide))).mpr h
    have hv := (ZMod.natCast_eq_natCast_iff _ _ _).mpr hu
    rw [Nat.cast_one,Nat.cast_pow,Nat.cast_ofNat,ZMod.pow_card] at hv
    have : 1 ≡ 4 [MOD j] := (ZMod.natCast_eq_natCast_iff _ _ _).mp (by simpa using hv)
    have hh := (Nat.modEq_iff_dvd' (by decide : 1 ≤ 4)).mp this
    have := Nat.le_of_dvd (by decide : 0 < 4-1) hh
    omega
  rw [part,heq,hcop.gcd_eq_one,Nat.div_one,hc]

theorem prime_exact {j x : ℕ} (hp : j.Prime) (hj : 5 ≤ j) (hx : x ∣ 4^j-1) :
    x = x.gcd 3 * (x.gcd (part 2 j) * x.gcd (part 2 (2*j))) := by
  have h5 : 2 < j := by omega
  have ho := hp.odd_of_ne_two (by omega)
  have hcop : Nat.Coprime 3 (part 2 j * part 2 (2*j)) := by
    rw [← part_double h5 ho]
    apply Nat.prime_three.coprime_iff_not_dvd.mpr
    intro h
    have h1 := (prime_part (by decide : 1 < 4) h5 Nat.prime_three h).2
    have h2 := Nat.le_of_dvd (by decide : 0 < 3-1) h1
    omega
  rw [← prime_parts hp hj] at hx
  have he := (Nat.gcd_mul_gcd_eq_iff_dvd_mul_of_coprime hcop).mpr hx
  rwa [(part_coprime (by decide : 1 < 2) h5 (show 2 < 2*j by omega)
    (by omega)).gcd_mul,eq_comm] at he

theorem prime_halves {j : ℕ} (hp : j.Prime) (hj : 5 ≤ j) :
    part 2 j = 2^j-1 ∧ 3*part 2 (2*j) = 2^j+1 := by
  have h5 : 2 < j := by omega
  have h3 : ¬ 3 ∣ 2^j-1 := by
    intro h
    have hu : 1 ≡ 2^j [MOD 3] := (Nat.modEq_iff_dvd' (Nat.one_le_pow _ _ (by decide))).mpr h
    have hv := (ZMod.natCast_eq_natCast_iff _ _ _).mpr hu
    rw [Nat.cast_one,Nat.cast_pow,Nat.cast_ofNat,show (2:ZMod 3) = -1 by decide,
      (hp.odd_of_ne_two (by omega)).neg_pow,one_pow] at hv
    exact (by decide : (1:ZMod 3) ≠ -1) hv
  have h1 := part_dvd (by decide : 1 < 2) h5
  have h2 : part 2 (2*j) ∣ 2^j+1 :=
    (Nat.div_dvd_of_dvd (Nat.gcd_dvd_left _ _)).trans (factors h5).2
  have h4 := prime_parts hp hj
  rw [(split h5).1,mul_left_comm] at h4
  have he : part 2 j = 2^j-1 := by
    apply Nat.dvd_antisymm h1
    apply (((split h5).2.of_dvd_right h2).dvd_of_dvd_mul_right)
    apply (Nat.prime_three.coprime_iff_not_dvd.mpr h3).symm.dvd_of_dvd_mul_left
    rw [← mul_assoc,mul_comm 3, mul_assoc,h4]
    exact dvd_mul_right ..
  rw [he] at h4
  exact ⟨he,Nat.eq_of_mul_eq_mul_left
    (Nat.sub_pos_of_lt (Nat.one_lt_two_pow (by omega : j ≠ 0))) h4⟩

end A211384Twin
