import A211384Bit19After
import A211384Bit19Rows

/-!
# Recovery bounds for every divisor without a first crossing
-/
namespace A211384Bit19
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy
open A211384Global A211384Edge A211384Prong A211384GreedyTable.Fifth
open A211384GrowthTriple A211384Short A211384EvenTriple A211384Jump17 Finset
open A211384Dual18 A211384Edge18
set_option maxHeartbeats 25000000
set_option maxRecDepth 48000
variable {N n p q r d u v z m x y t k C H i B : ℕ}

theorem over36 (hs : Six) (hm : 600≤ m) : 36*a m < a (6*m) := by
  have ht := hs (by omega : 155≤ m) (by omega : 12*m≤5*(5*m/2))
  have hu := hs (by omega : 155≤5*m/2) (by omega : 12*(5*m/2)≤5*(6*m))
  omega

theorem small_all (hs : Six) (hm : 600≤ m) (hp : 2≤p) (hp' : p≤21) :
    4*p^2*a m < a (2*(p*m)) := by
  have ha := pos _ (show 0< m by omega)
  have h₀ := thirty (by omega : 10≤ m)
  have h₁ := over36 hs hm
  by_cases h₂ : p≤3
  · interval_cases p
    · rw [show 2*(2*m)=4*m by omega];omega
    rw [show 2*(3*m)=6*m by omega];omega
  have bound (b : ℕ) (hb : p≤b) : 4*p^2*a m≤4*b^2*a m :=
    Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hb _))
  by_cases h₆ : p≤6
  · have := Nat.mul_le_mul_right m (show 4≤p by omega)
    have hh := (eightfold hm).trans (increasing.monotone (by omega : 8*m≤2*(p*m)))
    exact (bound 6 h₆).trans_lt (by omega)
  have h₇ := Nat.mul_le_mul_right m (show 7≤p by omega)
  by_cases h₁₀ : p≤10
  · exact (bound 10 h₁₀).trans_lt (over400 hm (by omega))
  have h₁₁ := Nat.mul_le_mul_right m (show 11≤p by omega)
  have h₃ := thirty (by omega : 10≤4*m)
  by_cases h₁₄ : p≤14
  · have := increasing.monotone (by omega : 4*(4*m)≤2*(p*m))
    exact (bound 14 h₁₄).trans_lt (by omega)
  have h₁₅ := Nat.mul_le_mul_right m (show 15≤p by omega)
  by_cases h₁₅' : p≤15
  · have hh := thirty (by omega : 10≤6*m)
    have := increasing.monotone (by omega : 4*(6*m)≤2*(p*m))
    exact (bound 15 h₁₅').trans_lt (by omega)
  have := Nat.mul_le_mul_right m (show 16≤p by omega)
  have hh := (eightfold (by omega : 600≤4*m)).trans
    (increasing.monotone (by omega : 8*(4*m)≤2*(p*m)))
  exact (bound 21 hp').trans_lt (by omega)

theorem all_products (hs : Six) (hm : 0< m) (hd : 2500000<p*m) (hp : 2≤p) :
    4*p^2 < mult 2 (p*m)*mult p m := by
  by_cases hl : 22≤p
  · exact big_factor four hm (by omega) hl
  have he := Nat.mul_le_mul_right m (show p≤21 by omega)
  have ht := small_all hs (by omega : 600≤ m) hp (by omega)
  rw [mult_eq 2 (p*m),mult_eq p m,←mul_assoc] at ht
  exact Nat.lt_of_mul_lt_mul_right ht

theorem each_divisor (hs : Six) (hd : 7≤d) (hv : mult 2 d=2) (hp : 2≤p) (h : p∣d) :
    2*p^2 < mult p (d/p) := by
  have he := Nat.mul_div_cancel' h
  have hm := Nat.pos_of_mul_pos_left (show 0<p*(d/p) by omega)
  have hh := all_products hs hm (by rw [he];exact low_double hd hv) hp
  rw [he,hv] at hh
  omega

end A211384Bit19
#print axioms A211384Bit19.over36
#print axioms A211384Bit19.small_all
#print axioms A211384Bit19.all_products
#print axioms A211384Bit19.each_divisor
