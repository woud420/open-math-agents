import A211384Bit19LogPrimes

/-!
# Explicit growth near double the index of a small quotient
-/
namespace A211384Bit19
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy
open A211384Global A211384Edge A211384Prong A211384GreedyTable.Fifth
open A211384GrowthTriple A211384Short A211384EvenTriple A211384Jump17 Finset
open A211384Dual18 A211384Edge18
set_option maxHeartbeats 25000000
set_option maxRecDepth 48000
variable {N n p q r d u v z m x y t k C H i B : ℕ}

theorem short_pay (hm : 2^127≤ m) (hk : 0<k) (hw : 1000000*k*costLog m≤3*m)
    (hz : 18*m≤5*z) (hb : a (9*m/5)≤2*a m) : k*a m < 2*a z := by
  obtain ⟨f,hf⟩ := A211384Six18.supply_log hm hw
  apply A211384Dyn19.jumps ((by decide : 2≤2^127).trans hm) (by decide : 0<2) hk f
  intro i
  obtain ⟨hp,hl,ht,hc⟩ := hf i
  exact ⟨hp,hl,by omega,(by decide +kernel : 2∣a 8).trans (term_dvd (by omega)),
    (by decide : 2∣a 3).trans (term_dvd (by omega)),(increasing.monotone (by omega)).trans hb⟩

theorem long_pay (hm : 2^128≤ m) (hk : 0<k) (hw : 1000000*k*costLog m≤3*m)
    (hb : a (2*m)≤4*a m) : k*a m < 2*a (4*m) := by
  obtain ⟨f,hf⟩ := supply_log hm hw
  apply A211384Dyn19.jumps ((by decide : 2≤2^128).trans hm) (by decide : 0<4) hk f
  intro i
  obtain ⟨hp,hl,ht,hc⟩ := hf i
  exact ⟨hp,hl,ht,(by decide +kernel : 4∣a 16).trans (term_dvd (by omega)),
    (by decide : 4∣a 3).trans (term_dvd (by omega)),(increasing.monotone (by omega)).trans hb⟩

theorem interval (hm : 2^127≤ m) (hv : mult 2 m=2)
    (hl : 9*m≤5*y) (hu : y≤2*m) :
    3*m < 4000000*costLog m*mult 2 y := by
  have hx := (by decide : 2≤2^127).trans hm
  have hb : a (2*m)=2*a m := by rw [mult_eq,hv]
  have hh := mult_lower (by omega : 0<y) 2
  by_contra! h
  have ht := short_pay hm (by omega : 0<4*mult 2 y)
    (by rw [show 1000000*(4*mult 2 y)*costLog m=4000000*costLog m*mult 2 y by ring];exact h)
    (by omega : 18*m≤5*(2*y)) ((increasing.monotone (by omega)).trans_eq hb)
  rw [mult_eq 2 y] at ht
  have hg := Nat.mul_le_mul_left (mult 2 y) ((increasing.monotone hu).trans_eq hb)
  rw [show 4*mult 2 y*a m=2*(mult 2 y*(2*a m)) by ring] at ht
  omega

theorem next_bound (hm : 2^128≤ m) (hv : mult 2 m≤4) :
    3*m < 2000000*costLog m*(mult 2 (2*m)*mult 2 m) := by
  have hx := (by decide : 2≤2^128).trans hm
  have hp := Nat.mul_pos (by decide : 0<2)
    (Nat.mul_pos ((by decide : 0<2).trans_le (mult_lower (by omega : 0<2*m) _))
      ((by decide : 0<2).trans_le (mult_lower (by omega : 0< m) _)))
  by_contra! h
  have ht := long_pay hm hp (by
    rw [show 1000000*(2*(mult 2 (2*m)*mult 2 m))*costLog m =
      2000000*costLog m*(mult 2 (2*m)*mult 2 m) by ring]
    exact h)
    (by rw [mult_eq];exact Nat.mul_le_mul_right _ hv)
  rw [show 4*m=2*(2*m) by omega,mult_eq 2 (2*m),mult_eq 2 m] at ht
  exact ht.ne (by ring)

end A211384Bit19
#print axioms A211384Bit19.short_pay
#print axioms A211384Bit19.long_pay
#print axioms A211384Bit19.interval
#print axioms A211384Bit19.next_bound
