import A211384Bit19Gains
import A211384AP19Rise

/-!
# Growth past the quadratic threshold at every prime dilation
-/
namespace A211384Bit19
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy
open A211384Global A211384Edge A211384Prong A211384GreedyTable.Fifth
open A211384GrowthTriple A211384Short A211384EvenTriple A211384Jump17 Finset
open A211384Dual18 A211384Edge18
set_option maxHeartbeats 25000000
set_option maxRecDepth 48000
variable {N n p q r d u v z m x y t k C H i B : ℕ}

def Six : Prop := ∀ {m n : ℕ}, 155≤ m → 12*m≤5*n → 6*a m<a n

theorem target49 (h : Four) (hm : 0< m) (hd : 35≤p*m) :
    p^49 ≤ (mult 2 (p*m)*mult p m)^20 ∧
      p^49*mult 2 m^20 ≤ 2^49*(mult 2 (p*m)*mult p m)^20 := by
  have hp := Nat.pos_of_mul_pos_right (show 0<p*m by omega)
  have hu := Nat.le_mul_of_pos_left m hp
  have hx : 1*a (2*(p*m))=mult 2 (p*m)*mult p m*a m := by
    rw [one_mul,mul_assoc,←mult_eq,←mult_eq]
  have hy : mult 2 m*a (2*(p*m))=mult 2 (p*m)*mult p m*a (2*m) := by
    rw [one_mul] at hx
    rw [hx,mult_eq 2 m]
    ring
  constructor
  · have ht := A211384Reflect19.all_49_bound h (by omega : 0<2*(p*m)) hm (by omega)
      (by omega) (show 1*(2*(p*m))=2*p*m by rw [one_mul,mul_assoc]) hx
    rw [one_pow,mul_one,mul_one,mul_pow] at ht
    exact Nat.le_of_mul_le_mul_left ht (by decide)
  have ht := A211384Reflect19.all_49_bound h (by omega : 0<2*(p*m)) (by omega : 0<2*m) (by omega)
    (by omega) (show 1*(2*(p*m))=p*(2*m) by rw [one_mul,mul_left_comm]) hy
  simpa only [mul_one] using ht

theorem big_factor (h : Four) (hm : 0< m) (hd : 35≤p*m) (hp : 22≤p) :
    4*p^2 < mult 2 (p*m)*mult p m := by
  have ht := (target49 h hm hd).1
  by_contra! hx
  have hh := ht.trans (Nat.pow_le_pow_left hx 20)
  rw [show (4*p^2)^20 = 4^20*p^40 by ring,show p^49=p^9*p^40 by ring] at hh
  have hb := Nat.le_of_mul_le_mul_right hh (by positivity)
  exact (not_le_of_gt ((by decide : 4^20 < 22^9).trans_le (Nat.pow_le_pow_left hp _))) hb

theorem small_prime (h : Four) (hs : Six) (hm : 600≤ m) (hp : p.Prime) (hp' : p≤21) :
    4*p^2*a m < a (2*(p*m)) := by
  have hp₀ := hp.two_le
  have h₀ := four_start h (by omega : 10≤ m)
  have ha := pos _ (by omega : 0< m)
  by_cases h₂ : p≤2
  · rw [show p=2 by omega,show 2*(2*m)=4*m by omega]
    omega
  by_cases h₃ : p≤3
  · rw [show p=3 by omega]
    have ht := hs (by omega : 155≤ m) (by omega : 12*m≤5*(5*m/2))
    have hu := hs (by omega : 155≤5*m/2) (by omega : 12*(5*m/2)≤5*(2*(3*m)))
    omega
  have hp₁ := hp.eq_two_or_odd
  have hi := Nat.mul_le_mul_right m (show 5≤p by omega)
  have bound (b : ℕ) (hb : p≤b) : 4*p^2*a m≤4*b^2*a m :=
    Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hb _))
  by_cases h₅ : p≤5
  · have hh := hs (by omega : 155≤4*m) (by omega : 12*(4*m)≤5*(2*(p*m)))
    exact (bound 5 h₅).trans_lt (by omega)
  by_cases h₇ : p≤7
  · have := Nat.mul_le_mul_right m (show 7≤p by omega)
    have hh := seven_halves (by omega : 600≤4*m) (by omega : 7*(4*m)≤2*(2*(p*m)))
    exact (bound 7 h₇).trans_lt (by omega)
  have hi' := Nat.mul_le_mul_right m (show 8≤p by omega)
  have h₁ := four_start h (by omega : 10≤4*m)
  by_cases h₁₄ : p≤14
  · have := increasing.monotone (by omega : 4*(4*m)≤2*(p*m))
    exact (bound 14 h₁₄).trans_lt (by omega)
  have h₁₅ : 16≤p := by
    by_contra! h'
    rw [show p=15 by omega] at hp
    exact (by decide : ¬Nat.Prime 15) hp
  have := Nat.mul_le_mul_right m h₁₅
  have h₂ := (double_le (by omega : 0<4*(4*m))).trans
    (increasing.monotone (by omega : 2*(4*(4*m))≤2*(p*m)))
  exact (bound 21 hp').trans_lt (by omega)

end A211384Bit19
#print axioms A211384Bit19.target49
#print axioms A211384Bit19.big_factor
#print axioms A211384Bit19.small_prime
