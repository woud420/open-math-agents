import A211384DilationPrimeCover

/-!
# An exact gcd and a forced factor of four when the larger term is a prime power
-/
namespace A211384Global
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy
set_option maxHeartbeats 2500000
set_option maxRecDepth 48000

variable {x y q j : ℕ}

theorem LightPair.power_gcd (h : LightPair x y) (ho : y≤x)
    (hg : 1 < incrementAt y) (hq : q.Prime) (ha : a x=q^j) :
    incrementAt x=1 ∧ incrementAt y=(a x).gcd (a y) ∧
    incrementAt y∣a (y-1) ∧ q∣incrementAt y := by
  let d := (a x).gcd (a y)
  let e := (a x).gcd (a (y-1))
  obtain ⟨h₀,_,h₁,_⟩ := h.rectangle_gcd ho hg
  obtain ⟨u,_,hu⟩ := (Nat.dvd_prime_pow hq).mp ((Nat.gcd_dvd_left (a x) (a y)).trans
    (dvd_of_eq ha))
  obtain ⟨v,_,hv⟩ := (Nat.dvd_prime_pow hq).mp ((Nat.gcd_dvd_left (a x) (a (y-1))).trans
    (dvd_of_eq ha))
  have hx := incrementAt_pos (show 0<x by have := h.left;omega)
  have h₂ := Nat.le_mul_of_pos_left (incrementAt y) hx
  have h₃ : u<v := by
    by_contra! hh
    have h₄ : e∣d := by unfold e d;rw [hu,hv];exact pow_dvd_pow q hh
    exact h₁.not_ge ((Nat.le_of_dvd (by omega : 0 < incrementAt y)
      (Nat.dvd_sub (h₄.trans (Nat.gcd_dvd_right ..)) (Nat.gcd_dvd_right ..))).trans h₂)
  have h₄ : d∣e := by unfold d e;rw [hu,hv];exact pow_dvd_pow q h₃.le
  have h₅ : d∣a (y-1) := h₄.trans (Nat.gcd_dvd_right ..)
  have h₆ : d ≤ incrementAt y := Nat.le_of_dvd (by omega : 0 < incrementAt y)
    (Nat.dvd_sub (Nat.gcd_dvd_right ..) h₅)
  have h₇ : incrementAt y=d := le_antisymm (h₂.trans h₀) h₆
  refine ⟨Nat.le_antisymm (Nat.le_of_mul_le_mul_right (by rw [one_mul];exact h₀.trans h₆)
    (by omega : 0 < incrementAt y)) hx,h₇,h₇.symm ▸ h₅,?_⟩
  have h₈ : 1≤u := by
    by_contra! hh
    rw [show u=0 by omega,pow_zero] at hu
    omega
  rw [h₇,show d=q^u from hu]
  simpa using pow_dvd_pow q h₈

theorem LightPair.power_four (h : LightPair x y) (ho : y≤x)
    (hg : 1 < incrementAt y) (hq : q.Prime) (ha : a x=q^j)
    (hd : 3∣y) (he : 4∣y-1) :
    q=2 ∧ 4∣incrementAt y := by
  obtain ⟨_,h₁,h₂,_⟩ := h.power_gcd ho hg hq ha
  have h₃ := (show 4∣a 3 by decide).trans (term_dvd hd)
  have h₄ := (show 2∣a 4 by decide).trans (term_dvd he)
  have h₅ : 2∣incrementAt y := Nat.dvd_sub ((show 2∣4 by decide).trans h₃) h₄
  have h₆ : 2∣q^j := h₅.trans ((dvd_of_eq h₁).trans ((Nat.gcd_dvd_left ..).trans (dvd_of_eq ha)))
  have h₇ := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hq).mp (Nat.prime_two.dvd_of_dvd_pow h₆)
  have h₈ : 2≤j := by
    by_contra! hh
    have hx := h.right
    have hy : x≤a x := increasing.id_le _
    have hh' : 4 ≤ y := Nat.le_of_dvd (by omega : 0 < y-1) he |>.trans (Nat.sub_le ..)
    rw [←h₇] at ha
    interval_cases j <;> norm_num at ha <;> omega
  refine ⟨h₇.symm,?_⟩
  rw [h₁,ha,←h₇]
  exact Nat.dvd_gcd (pow_dvd_pow _ h₈) h₃

end A211384Global
#print axioms A211384Global.LightPair.power_gcd
#print axioms A211384Global.LightPair.power_four
