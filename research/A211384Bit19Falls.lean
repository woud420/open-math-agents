import A211384Bit19Divisors

/-!
# Forcing a preceding quotient of two at twenty-five and eighty-one times a prime
-/
namespace A211384Bit19
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy
open A211384Global A211384Edge A211384Prong A211384GreedyTable.Fifth
open A211384GrowthTriple A211384Short A211384EvenTriple A211384Jump17 Finset
open A211384Dual18 A211384Edge18
set_option maxHeartbeats 25000000
set_option maxRecDepth 48000
variable {N n p q r d u v z m x y t k C H i B : ℕ}

theorem no25 (hq : q.Prime) (hv : mult 2 (25*q)=2) (hw : 2< mult 2 (25*q-1)) : False := by
  have := hq.two_le
  have hx := low_double (by omega) hv
  have ha := (five_double_reset hq hv hw).1
  have ht := (eightfold (by omega : 600≤5*q)).trans
    (increasing.monotone (show 8*(5*q)≤2*(25*q) by omega))
  rw [mult_eq 2 (25*q),hv,ha] at ht
  have := pos (5*q) (by omega)
  omega

theorem small_six (hs : Six) (hm : 600≤ m) (hv : mult 2 (3*m)=2)
    (hh : mult 3 m≤146) : 5≤ mult 2 m ∧ 3*mult 2 m < mult 3 m ∧ mult 2 m∣2*mult 3 m := by
  have hz := pos _ (show 0< m by omega)
  have hx : a (6*m)=2*mult 3 m*a m := by
    rw [show 6*m=2*(3*m) by omega,mult_eq 2 (3*m),hv,mult_eq 3 m,mul_assoc]
  have h₀ := hs (by omega : 155≤2*m) (by omega : 12*(2*m)≤5*(6*m))
  rw [hx,mult_eq 2 m,←mul_assoc] at h₀
  have h₁ := Nat.lt_of_mul_lt_mul_right h₀
  have h₂ := term_dvd (show 2*m∣6*m from ⟨3,by omega⟩)
  rw [hx,mult_eq 2 m] at h₂
  refine ⟨?_,by omega,Nat.dvd_of_mul_dvd_mul_right hz h₂⟩
  by_contra! he
  have h₃ := (after_low hm (by omega)).trans (increasing (show 4*m-1<6*m by omega))
  rw [hx] at h₃
  have := Nat.lt_of_mul_lt_mul_right h₃
  omega

theorem no81 (hs : Six) (hq : q.Prime) (hv : mult 2 (81*q)=2) (hw : 2< mult 2 (81*q-1)) :
    False := by
  have := hq.two_le
  have hd := low_double (by omega) hv
  have hc : Cut 3 2 (3^3*q) 2 2 37 := Cut.at_power (t:=1) Nat.prime_three hq (by decide +kernel)
  have hx : mult 3 (27*q)∣74 := by
    rw [show 27*q=3^3*q by omega]
    rcases (drop_two (by omega) hv hw).2.1 with h|h
    · exact ((hc.weaken Nat.prime_three (by decide) (by decide : 2*1∣2*2)).dvd
        Nat.prime_three (by omega) (by omega) (by decide) (by decide)
        (by rw [one_mul,show 3*(3^3*q)=81*q by omega];exact h)
        (by rwa [show 3*(3^3*q)=81*q by omega])).trans (by decide)
    exact hc.dvd Nat.prime_three (by omega) (by omega) (by decide) (by decide)
      (by rwa [show 3*(3^3*q)=81*q by omega]) (by rwa [show 3*(3^3*q)=81*q by omega])
  have hu := Nat.le_of_dvd (by decide : 0<74) hx
  obtain ⟨hl,hn,hb⟩ := small_six hs (by omega : 600≤27*q) (by rwa [show 3*(27*q)=81*q by omega])
    (by omega)
  have hh := hb.trans (Nat.mul_dvd_mul_left _ hx)
  have he : ∀ j : Fin 25, 5≤j.val → ¬j.val∣148 := by decide
  exact he ⟨mult 2 (27*q),by omega⟩ hl hh

end A211384Bit19
#print axioms A211384Bit19.no25
#print axioms A211384Bit19.small_six
#print axioms A211384Bit19.no81
