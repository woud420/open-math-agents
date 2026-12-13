import A211384SquareInterval

/-!
# Residues of the unrestricted multiplier at prime squares

Write X = a(p) = Y+1. At a unit step, B = a(p²−1) = Y(XH+1).
For every common divisor q of B and Y³, multiplication by Y−1 gives
q ∣ Y(H+1−Y) in the sense of congruences. In particular q = 216
works for every prime p ≥ 5. The terms may have arbitrary factorizations.
-/

namespace A211384FreeResidue
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1
open A211384Prefix A211384Research

set_option maxRecDepth 16000
set_option maxHeartbeats 1100000

theorem cubic {Y H q : ℕ} (hq : 0 < q)
    (h : q ∣ Y*((Y+1)*H+1)) (hc : q ∣ Y^3) :
    H+1 ≡ Y [MOD q / q.gcd Y] := by
  apply Nat.ModEq.cancel_left_div_gcd hq
  have h₀ := (dvd_mul_of_dvd_right h Y).modEq_zero_nat
  have h₁ := (dvd_mul_of_dvd_left hc H).modEq_zero_nat
  have h₂ : Y*(Y*((Y+1)*H+1)) + Y*(H+1) =
      Y^3*H + Y*((Y+1)*H+1) + Y*Y := by ring
  exact Nat.ModEq.add_left_cancel (h₀.trans (h₁.add h.modEq_zero_nat).symm)
    (by rw [h₂])

private theorem twenty_four {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) :
    24 ∣ p^2-1 := by
  have h2 : ¬ 2 ∣ p := by
    intro hh
    rcases (Nat.dvd_prime hp).mp hh with h|h <;> omega
  have h3 : ¬ 3 ∣ p := by
    intro hh
    rcases (Nat.dvd_prime hp).mp hh with h|h <;> omega
  have table : ∀ i : Fin 24, ¬ 2 ∣ i.val → ¬ 3 ∣ i.val → i.val^2 % 24 = 1 := by decide
  have ht : p^2 % 24 = 1 := by
    rw [Nat.pow_mod]
    exact table ⟨p%24, by omega⟩ (by change ¬ 2 ∣ p%24; omega)
      (by change ¬ 3 ∣ p%24; omega)
  omega

theorem forced {p H : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p)
    (hb : a (p^2-1) = a (p-1)*(a p*H+1)) :
    6 ∣ a (p-1) ∧ 216 ∣ a (p^2-1) ∧
    H+2 ≡ a p [MOD 216 / Nat.gcd 216 (a (p-1))] := by
  have ht : 216 ∣ a (p^2-1) :=
    (show 216 ∣ a 24 by decide +kernel).trans (term_dvd (twenty_four hp hp5))
  have hx := OMA.A211384.prime_increment p (by omega) hp
  have he : 2 ∣ p-1 := by
    obtain ⟨j,hj⟩ := hp.odd_of_ne_two (by omega)
    omega
  have h3 := (show 3 ∣ a 2 by decide).trans (term_dvd he)
  have h2 : 2 ∣ a (p-1) := by
    have ht' := (show 2 ∣ 216 by decide).trans ht
    rw [hb] at ht'
    rcases Nat.prime_two.dvd_mul.mp ht' with h|h
    · exact h
    by_contra hn
    have h' := dvd_mul_of_dvd_left (show 2 ∣ a p by omega) H
    omega
  have h6 : 6 ∣ a (p-1) := by omega
  refine ⟨h6,ht,?_⟩
  rw [hb,hx] at ht
  have hc := cubic (by decide : 0 < 216) ht (by
    simpa using pow_dvd_pow_of_dvd h6 3)
  rw [hx,show H+2=H+1+1 by omega]
  exact hc.add (Nat.ModEq.refl 1)

theorem split {p H : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p)
    (hb : a (p^2-1) = a (p-1)*(a p*H+1)) :
    (a p % 54 = 1 ∨ H % 3 = 2) ∧
    (a p % 8 = 1 ∨ Odd H) ∧
    (H % 6 = 0 ∨ H % 6 = 4 → a p % 216 = 1) := by
  obtain ⟨h6,ht,_⟩ := forced hp hp5 hb
  have hx := OMA.A211384.prime_increment p (by omega) hp
  rw [hb] at ht
  have hh : a p*H+1 ≡ H+1 [MOD 6] := by
    have hm : a p ≡ 1 [MOD 6] := by rw [hx]; exact h6.modEq_zero_nat.add (Nat.ModEq.refl 1)
    simpa using (hm.mul_right H).add (Nat.ModEq.refl 1)
  have h3 : a p % 54 = 1 ∨ H % 3 = 2 := by
    by_cases hh' : 3 ∣ H+1
    · right; omega
    have hc := (Nat.prime_three.coprime_iff_not_dvd.mpr
      (fun h => hh' ((hh.dvd_iff (by decide : 3 ∣ 6)).mp h))).pow_left 3
    have h27 : 27 ∣ a (p-1) := hc.dvd_of_dvd_mul_right
      ((show 3^3 ∣ 216 by decide).trans ht)
    left; omega
  have h2 : a p % 8 = 1 ∨ Odd H := by
    by_cases hh' : 2 ∣ H+1
    · right; rw [Nat.odd_iff]; omega
    have hc := (Nat.prime_two.coprime_iff_not_dvd.mpr
      (fun h => hh' ((hh.dvd_iff (by decide : 2 ∣ 6)).mp h))).pow_left 3
    have h8 : 8 ∣ a (p-1) := hc.dvd_of_dvd_mul_right
      ((show 2^3 ∣ 216 by decide).trans ht)
    left; omega
  refine ⟨h3,h2,?_⟩
  rw [Nat.odd_iff] at h2
  omega

theorem unit {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p)
    (hu : a (p^2) = a (p^2-1)+1) :
    ∃ H : ℕ, 0 < H ∧ a (p^2) = a p*(a (p-1)*H+1) ∧
      H+2 ≡ a p [MOD 216 / Nat.gcd 216 (a (p-1))] ∧
      (a p % 54 = 1 ∨ H % 3 = 2) ∧
      (a p % 8 = 1 ∨ Odd H) ∧
      (H % 6 = 0 ∨ H % 6 = 4 → a p % 216 = 1) := by
  obtain ⟨L,r,hL,_,hb,_,ha⟩ := A211384SquareInterval.decomposition hp (by omega) hu
  exact ⟨L+r,by omega,ha,(forced hp hp5 hb).2.2,split hp hp5 hb⟩

end A211384FreeResidue
