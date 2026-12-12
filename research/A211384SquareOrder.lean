import A211384Multiples

/-!
# An extra order restriction from the term at 120
-/

namespace A211384SquareOrder
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384Research A211384Multiples
set_option maxHeartbeats 1000000
set_option maxRecDepth 8000

private theorem check : 49 ∣ a 120 := by
  rw [← A211384Pairs.prefix_exact 120 (by decide) (by decide) |>.1]
  decide +kernel

private theorem order {s r : ℕ} (h : 49 ∣ 2^r*(2^(s-r)-1)) : 21 ∣ s-r := by
  have hd := ((by decide : Nat.Coprime 49 2).pow_right r).dvd_of_dvd_mul_left h
  have hpow : 1 ≡ 2^(s-r) [MOD 49] :=
    (Nat.modEq_iff_dvd' Nat.one_le_two_pow).mpr hd
  have hmod : 2^((s-r)%21) ≡ 1 [MOD 49] := by
    have hh : 2^(s-r) ≡ 2^((s-r)%21) [MOD 49] := by
      calc
        _ = 2^(21*((s-r)/21) + (s-r)%21) := by rw [Nat.div_add_mod]
        _ = (2^21)^((s-r)/21) * 2^((s-r)%21) := by rw [pow_add,pow_mul]
        _ ≡ 1^((s-r)/21) * 2^((s-r)%21) [MOD 49] :=
          ((by decide : 2^21 ≡ 1 [MOD 49]).pow _).mul_right _
        _ = _ := by simp
    exact (hpow.trans hh).symm
  have table : ∀ k : Fin 21, 2^k.val ≡ 1 [MOD 49] → k.val = 0 := by decide
  exact Nat.dvd_of_mod_eq_zero (table ⟨(s-r)%21,by omega⟩ hmod)

theorem periods {p j k : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) (hj : a p=4^j)
    (hv : IsPrimePow (a (3*p^2)))
    (hd : 120 ∣ p^2-1) (hk : ∀ u : ℕ, 2 ≤ u → 63 ∣ j*u → k ≤ u) :
    16*(a p)^k ≤ a (3*p^2) := by
  have ht : a p=2^(2*j) := by rw [pow_mul,hj]; rfl
  have ht' : 1 < 2*j := by
    by_contra! h
    rw [show j=0 by omega,pow_zero] at hj
    have : p ≤ a p := A211384Prefix.increasing.id_le _
    omega
  obtain ⟨v,hv'⟩ := prime_power_at_multiple_of_three (dvd_mul_right ..) hv
  have hA : a (p^2) ∣ 2^v := by rw [hv']; exact term_dvd (dvd_mul_left ..)
  obtain ⟨s,_,hs⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hA
  obtain ⟨r,hr,_,hs',hdiv,he⟩ := square hp hp5 ht' ht hs
  obtain ⟨u,hu⟩ := (Nat.dvd_lcm_left (2*j) 18).trans hdiv
  have h₁ := (Nat.dvd_lcm_right (2*j) 18).trans hdiv
  have hu' : 2 ≤ u := by
    by_contra! hh
    have := Nat.mul_le_mul_left (2*j) (show u≤1 by omega)
    rw [mul_one] at this
    omega
  have h₇ := check.trans (term_dvd hd)
  rw [he] at h₇
  have h₂₁ := order (s:=s) (r:=r) h₇
  have h₉ : 63 ∣ j*u := by rw [mul_assoc] at hu; omega
  have h₂ := Nat.mul_le_mul_left (2*j) (hk u hu' h₉)
  have h₃ : s < v := by
    apply (Nat.pow_lt_pow_iff_right (by decide : 1 < (2:ℕ))).mp
    rw [← hs,hv']
    exact A211384Prefix.increasing (by nlinarith)
  rw [← hv',ht,show (16:ℕ)=2^4 by decide,← pow_mul,← pow_add]
  exact Nat.pow_le_pow_right (by decide) (by omega)


/-- At least 63 full exponent periods are necessary when j is coprime
to 21 and 120 divides the predecessor index of the square. -/
theorem many {p j : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) (hj : a p=4^j)
    (hv : IsPrimePow (a (3*p^2))) (hd : 120 ∣ p^2-1) (hc : Nat.Coprime 21 j) :
    16*(a p)^63 ≤ a (3*p^2) := by
  apply periods hp hp5 hj hv hd
  intro u hu h
  have h₁ : Nat.Coprime 63 j := (hc.pow_left 2).of_dvd_left (by decide : 63 ∣ 21^2)
  exact Nat.le_of_dvd (by omega) (h₁.dvd_of_dvd_mul_left h)

end A211384SquareOrder
