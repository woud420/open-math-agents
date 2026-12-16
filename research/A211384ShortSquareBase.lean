import A211384ShortBinary
import A211384APPowerCut

/-!
# Quadratic growth on the first interval of ratios
-/
namespace A211384Short
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy
open A211384Global A211384Edge A211384Prong A211384GreedyTable.Fifth
set_option maxHeartbeats 5000000
set_option maxRecDepth 48000

variable {m n N : ℕ}

theorem four_value (hm : 200 ≤ m) (hn : 4*m≤N) (he : ¬Earlier N) :
    18*a m ≤ a (4*m) := by
  rw [mult_eq]
  exact Nat.mul_le_mul_right _ (four_eighteen hm hn he)

theorem twenty_base (hm : 2^127 ≤ m) (hn : 20*m≤n) (hu : n≤N) (he : ¬Earlier N) :
    576*a m < a n := by
  let x := (63*m+15)/16
  let y := (9*x+3)/4
  have hx : 63*m≤16*x := by unfold x;omega
  have hy : 9*x≤4*y := by unfold y;omega
  have hz : 9*y≤4*n := by unfold y x; norm_num at hm;omega
  have h₀ := A211384AP.sixteen_big hm hx (by omega) he
  have h₁ := two_ninth (by omega) hy (by omega) he
  have h₂ := two_ninth (by omega) hz hu he
  omega

theorem twenty_three_base (hm : 2^127 ≤ m) (hn : 23*m≤n) (hu : n≤N) (he : ¬Earlier N) :
    960*a m < a n := by
  have h₀ := ten_free (by norm_num at hm;omega : 600 ≤ m) (by omega) he
  have h₁ := two_ninth (m:=10*m) (by omega) (by omega) hu he
  omega

theorem twenty_six_base (hm : 2^127 ≤ m) (hn : 26*m≤n) (hu : n≤N) (he : ¬Earlier N) :
    1296*a m < a n := by
  let x := (9*m+3)/4
  let y := (9*x+3)/4
  let z := (9*y+3)/4
  have hx : 9*m≤4*x := by unfold x;omega
  have hy : 9*x≤4*y := by unfold y;omega
  have hz : 9*y≤4*z := by unfold z;omega
  have ht : 9*z≤4*n := by unfold z y x;norm_num at hm;omega
  have h₀ := two_ninth hm hx (by omega) he
  have h₁ := two_ninth (by omega) hy (by omega) he
  have h₂ := two_ninth (by omega) hz (by omega) he
  have h₃ := two_ninth (by omega) ht hu he
  omega

theorem thirty_six_base (hm : 2^127 ≤ m) (hn : 36*m≤n) (hu : n≤N) (he : ¬Earlier N) :
    1944*a m < a n := by
  have h₀ := four_value (by norm_num at hm;omega : 200 ≤ m) (by omega) he
  have h₁ := four_value (m:=4*m) (by omega) (by omega) he
  have h₂ := two_ninth (m:=4*(4*m)) (by omega) (by omega) hu he
  omega

theorem forty_base (hm : 600 ≤ m) (hn : 40*m≤n) (hu : n≤N) (he : ¬Earlier N) :
    2880*a m < a n := by
  have h₀ := ten_free hm (by omega) he
  have h₁ := four_value (m:=10*m) (by omega) (by omega) he
  have := increasing.monotone (show 4*(10*m)≤n by omega)
  omega

end A211384Short
#print axioms A211384Short.twenty_base
#print axioms A211384Short.twenty_three_base
#print axioms A211384Short.twenty_six_base
#print axioms A211384Short.thirty_six_base
#print axioms A211384Short.forty_base
