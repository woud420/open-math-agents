import A211384Bit19Compensation

/-!
# A small prime upper bound on the recovered multiplier is impossible
-/
namespace A211384Bit19
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy
open A211384Global A211384Edge A211384Prong A211384GreedyTable.Fifth
open A211384GrowthTriple A211384Short A211384EvenTriple A211384Jump17 Finset
open A211384Dual18 A211384Edge18
set_option maxHeartbeats 25000000
set_option maxRecDepth 48000
variable {N n p q r d u v z m x y t k C H i B : ℕ}

theorem seven_two (hm : 600≤ m) (hn : 36*m≤5*n) : 60*a m<a n := by
  have hh := twenty (by omega : 600≤2*m) (by omega : 18*(2*m)≤5*n)
  rcases le_total m (2^127) with h|h
  · have := A211384Universal.Budget.effective (m:=m) (z:=n) hm
      (h.trans (by decide)) (by omega)
    omega
  have h₀ := mult_lower (by omega : 0< m) 2
  by_cases hh' : mult 2 m=2
  · have ha : a (2*m)=2*a m := by rw [mult_eq,hh']
    have := A211384Dyn19.rebound h (by omega : 18*m≤5*n)
      ((increasing.monotone (by omega)).trans_eq ha)
    omega
  have h₁ := Nat.mul_le_mul_right (a m) (show 3≤ mult 2 m by omega)
  rw [←mult_eq] at h₁
  omega

theorem huge (hm : 600≤ m) (hv : mult 2 m≤4) (hp : p=11 ∨ p=13) :
    (if p=11 then 5132 else 15404)*a m < a (2*(p*m)) := by
  by_cases hs : 2^128≤ m
  · have hh := four_large hs (by rw [mult_eq];exact Nat.mul_le_mul_right _ hv)
    have := Nat.mul_le_mul_right m (show 11≤p by omega)
    have := increasing (show 4*m-1<2*(p*m) by omega)
    split <;> omega
  have h₀ := A211384Universal.Budget.effective (m:=m) (z:=7*m/2) hm (by omega) (by omega)
  rcases hp with rfl|rfl
  · have := thirty (by omega : 10≤7*m/2)
    have := increasing (show 4*(7*m/2)<2*(11*m) by omega)
    simp only [if_true]
    omega
  have := seven_two (by omega : 600≤7*m/2) (by omega : 36*(7*m/2)≤5*(2*(13*m)))
  simp only [show ¬(13:ℕ)=11 by decide,if_false]
  omega

theorem small_prime_cap (hm : 600≤ m) (hp : p=11 ∨ p=13) (ht : t.Prime)
    (hu : 4*t ≤ (if p=11 then 5132 else 15404))
    (hv : mult 2 (p*m)=2) (hb : mult p m∣2*t) : False := by
  have h₁ := Nat.mul_dvd_mul_left 2 hb
  have h₂ : mult p (2*m)*mult 2 m = 2*mult p m := by
    apply Nat.eq_of_mul_eq_mul_right (pos m (by omega))
    rw [mul_assoc,mul_assoc,←mult_eq,←mult_eq,←mult_eq,mul_left_comm p,mult_eq 2 (p*m),hv]
  rw [←h₂,←mul_assoc 2] at h₁
  have h₃ := mult_lower (by omega : 0<2*m) p
  have hx : mult 2 m ≤ 4 := by
    obtain ⟨c,hc⟩ := h₁
    have hd : t∣mult p (2*m)*mult 2 m*c := by rw [←hc];exact dvd_mul_left t (2*2)
    rw [mul_assoc (mult p (2*m))] at hd hc
    rcases ht.dvd_mul.mp hd with ht'|ht'
    · have hy := Nat.mul_dvd_mul ht' (dvd_mul_right (mult 2 m) c)
      rw [←hc,mul_comm t] at hy
      exact Nat.le_of_dvd (by decide) (Nat.dvd_of_mul_dvd_mul_right ht.pos hy)
    have hy := Nat.mul_dvd_mul (dvd_refl (mult p (2*m))) ht'
    rw [←hc] at hy
    have := Nat.le_of_dvd (by decide : 0<2*2) (Nat.dvd_of_mul_dvd_mul_right ht.pos hy)
    omega
  have hy := huge hm hx hp
  rw [mult_eq 2 (p*m),hv,mult_eq p m,←mul_assoc] at hy
  have := Nat.lt_of_mul_lt_mul_right hy
  have := Nat.le_of_dvd (show 0<2*t by have := ht.pos;omega) hb
  omega

end A211384Bit19
#print axioms A211384Bit19.seven_two
#print axioms A211384Bit19.huge
#print axioms A211384Bit19.small_prime_cap
