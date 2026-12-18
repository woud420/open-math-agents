import A211384Direct25Prime

/-!
# Earlier indices forcing a zero trial residue

An arbitrary odd factor at the trial shift need only cover the
part left over after the even modulus is cancelled. At a prime
power previous multiplier, any least failure has base three,
and a drop whose power of three is constrained by the stride.
-/

namespace A211384Direct25
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1
open A211384ABC A211384Greedy
set_option maxHeartbeats 3000000
variable {X Y G k l n p q t U V A B H g d i u v x y : ℕ}

open A211384Direct22 A211384Direct23 A211384Direct24
variable {r e z : ℕ}

theorem supply (hd : 3≤d) (hu : Bad (2*d))
    (hi : i∣2*d-1) (hj : a i∣a (2*(d-1))+3-1)
    (hv : M (2*d-1)<3*a i+2) : rise d=3 := by
  have h₀ := (data hd hu).2.1
  by_cases hh : i=2*d-1
  · subst i
    have h₂ := Nat.le_of_dvd (by omega : 0<a (2*(d-1))+3-1) hj
    unfold rise at *
    omega
  have h₁ : a i∣M (2*d-1) := by
    exact Finset.dvd_lcm (Nat.mem_properDivisors.mpr ⟨hi,lt_of_le_of_ne
      (Nat.le_of_dvd (by omega) hi) hh⟩)
  have h₂ : 3∣M (2*d) := (show 3∣a 2 by decide).trans
    (Finset.dvd_lcm (Nat.mem_properDivisors.mpr ⟨dvd_mul_right ..,by omega⟩))
  have h₃ : 3∣a (2*(d-1))+3 := dvd_add ((show 3∣a 2 by decide).trans
    (term_dvd (dvd_mul_right ..))) (dvd_refl _)
  have h₄ : 3*a i∣anchor d 3 :=
    Nat.mul_dvd_mul (Nat.dvd_gcd h₂ h₃) (Nat.dvd_gcd h₁ hj)
  have h₅ : 0< anchor d 3 := Nat.mul_pos
    (Nat.gcd_pos_of_pos_left _ (modulus_pos (by omega)))
    (Nat.gcd_pos_of_pos_left _ (modulus_pos (by omega)))
  have h₆ := Nat.le_of_dvd h₅ h₄
  exact le_antisymm (upper hd hu (by omega)) h₀

theorem power (hd : 26≤d) (hn : ¬d.Prime) (hu : Bad (2*d))
    (he : ¬Earlier (2*d)) (ht : rise d=mult 2 (d-1))
    (hp : r.Prime) (hl : mult 2 (d-1)=r^e) :
    r=3 ∧ 3∣a d ∧ ¬mult 2 (d-1)∣stride 2 d ∧
      3∣missing (mult 2 (d-1)) (stride 2 d) ∧
      a d/M d < missing (mult 2 (d-1)) (stride 2 d) := by
  have h₀ := (data (by omega) hu).2.2.2
  rw [ht,hl] at h₀
  have h₁ := (Nat.prime_three.dvd_of_dvd_pow h₀)
  have h₂ : r=3 := by have := (Nat.dvd_prime hp).mp h₁;omega
  have h₃ : a d/M d < Nat.gcd (a d) (missing (mult 2 (d-1)) (stride 2 d)) := by
    by_contra! hh
    exact he (stripped hd hn hu ht hh).2.1
  let z := missing (mult 2 (d-1)) (stride 2 d)
  have h₄ : z∣3^e := by
    have h₅ : (mult 2 (d-1)).gcd (stride 2 d)*z=mult 2 (d-1) :=
      Nat.mul_div_cancel' (Nat.gcd_dvd_left ..)
    rw [←h₂,←hl,←h₅]
    exact dvd_mul_left ..
  have h₅ := Nat.div_pos (Nat.le_of_dvd (pos _ (show 0<d by omega))
    (modulus_dvd (by omega))) (modulus_pos (by omega))
  have h₆ := (Nat.gcd_dvd_right (a d) z).trans h₄
  obtain ⟨i,_,h₇⟩ := (Nat.dvd_prime_pow Nat.prime_three).mp h₆
  change a d/M d < (a d).gcd z at h₃
  have h₈ : 0< i := by by_contra! h;rw [show i=0 by omega,pow_zero] at h₇;omega
  have h₉ : 3∣(a d).gcd z := h₇.symm ▸ dvd_pow_self _ h₈.ne'
  have h₁₀ := Nat.le_of_dvd (missing_pos (stride 2 d)
    ((show 0<2 by decide).trans_le (mult_lower (by omega : 0<d-1) _))) (Nat.gcd_dvd_right (a d) z)
  refine ⟨h₂,h₉.trans (Nat.gcd_dvd_left ..),?_,h₉.trans (Nat.gcd_dvd_right ..),h₃.trans_le h₁₀⟩
  intro hh
  have hz : z=1 := by
    unfold z missing
    rw [Nat.gcd_eq_left hh,Nat.div_self ((show 0<2 by decide).trans_le (mult_lower (by omega) _))]
  change (a d).gcd z≤z at h₁₀
  omega

end A211384Direct25
#print axioms A211384Direct25.supply
#print axioms A211384Direct25.power
