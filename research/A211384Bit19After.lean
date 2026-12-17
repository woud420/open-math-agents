import A211384Bit19Verified
import A211384Dyn19Jumps

/-!
# A uniform compensation after doubling quotients at most four
-/
namespace A211384Bit19
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy
open A211384Global A211384Edge A211384Prong A211384GreedyTable.Fifth
open A211384GrowthTriple A211384Short A211384EvenTriple A211384Jump17 Finset
open A211384Dual18 A211384Edge18
set_option maxHeartbeats 25000000
set_option maxRecDepth 48000
variable {N n p q r d u v z m x y t k C H i B : ℕ}

theorem four_large (hm : 2^128≤ m) (hd : a (2*m)≤4*a m) :
    50000*a m<a (4*m-1) := by
  obtain ⟨f,hf⟩ := supply32 hm (by decide : 100001≤100001)
  let g : Fin 100000 ↪o ℕ := (Fin.castLEOrderEmb (by decide : 100000≤100001)).trans f
  have h₀ : 2≤ m := by norm_num at hm;omega
  have hh : 100000*a m<2*a (4*m-1) := by
    apply A211384Dyn19.jumps h₀ (by decide : 0<4) (by decide) g
    intro i
    obtain ⟨hp,hl,hu,ht⟩ := hf (Fin.castLE (by decide : 100000≤100001) i)
    change (g i).Prime at hp
    change m<g i at hl
    change 3*g i<4*m at hu
    change g i%32=11 at ht
    have hh := f.strictMono (show Fin.castLE (by decide : 100000≤100001) i < (100000 : Fin 100001)
      from i.isLt)
    change g i<f 100000 at hh
    have h₁ := (hf 100000).2.2.1
    exact ⟨hp,hl,by omega,
      (by decide +kernel : 4∣a 16).trans (term_dvd (by omega)),
      (by decide : 4∣a 3).trans (term_dvd (by omega)),
      (increasing.monotone (by omega)).trans hd⟩
  omega

theorem after_low (hm : 600≤ m) (hv : mult 2 m≤4) : 292*a m<a (4*m-1) := by
  have ha := pos m (by omega)
  rcases le_total m (2^128) with h|h
  · have := A211384Universal.Budget.effective (m:=m) (z:=4*m-1) hm h (by omega)
    omega
  have := four_large h (by rw [mult_eq];exact Nat.mul_le_mul_right _ hv)
  omega

theorem after_small (hm : 600≤ m) (hv : mult 2 m≤4) :
    292< mult 2 (2*m)*mult 2 m := by
  have h := (after_low hm hv).trans (increasing (show 4*m-1<4*m by omega))
  rw [show 4*m=2*(2*m) by omega,mult_eq 2 (2*m),mult_eq 2 m,←mul_assoc] at h
  exact Nat.lt_of_mul_lt_mul_right h

theorem eightfold (hm : 600≤ m) : 150*a m≤a (8*m) := by
  by_cases h : mult 2 m≤4
  · exact (show 150*a m≤a (4*m-1) by have := after_low hm h;omega).trans
      (increasing.monotone (by omega))
  have hh := thirty (by omega : 10≤2*m)
  rw [mult_eq 2 m,show 4*(2*m)=8*m by omega] at hh
  have := Nat.mul_le_mul_right (a m) (show 5≤ mult 2 m by omega)
  omega

end A211384Bit19
#print axioms A211384Bit19.four_large
#print axioms A211384Bit19.after_low
#print axioms A211384Bit19.after_small
#print axioms A211384Bit19.eightfold
