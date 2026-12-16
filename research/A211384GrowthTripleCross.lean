import A211384GrowthTripleWeighted

/-!
# A comparison using two shifts in the even case
-/
namespace A211384GrowthTriple
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy
open A211384Global A211384Edge A211384Prong A211384Tri A211384GreedyTable.Fifth
set_option maxHeartbeats 6000000
set_option maxRecDepth 48000
variable {N n p q r d u v z m x y l : ℕ}
open A211384Short.Triple
variable {k D H t : ℕ}

variable {L : ℕ}

theorem even_upper (hq : q.Prime) (hr : r.Prime) (hq₀ : 3≤q)
    (hv : mult 2 (2*q*r)=2) (hw : 2 < mult 2 (2*q*r-1))
    (hd : M (2*q*r)*singles 2 q r*L ∣ pairs 2 q r*A211384Short.Triple.overlap 2 q r) :
    ∃ H, (H=1 ∨ H=2 ∧ mult 2 (2*q*r-1)=3) ∧
      L*(a (2*(2*q*r))*singles 2 q r) ≤ (2*H)*pairs 2 q r := by
  obtain ⟨H,hH,ht⟩ := weighted_drop Nat.prime_two hq hr hv hw hd
  have h₀ := hq.eq_two_or_odd
  have h₁ := (show 3∣a 2 by decide).trans (term_dvd (by omega : 2∣q-1))
  have h₂ := OMA.A211384.prime_increment q hq₀ hq
  have h₃ := Nat.prime_three.coprime_iff_not_dvd.mpr (show ¬3∣a q by omega)
  unfold A211384Short.Triple.overlap at ht
  rw [show a 2=3 by decide,h₃.gcd_eq_one,Nat.gcd_one_left,mul_one] at ht
  exact ⟨H,hH,ht⟩

theorem cross (hq : 0<q) (hr : 0<r) (hx : 0<x) (hy : 0<y) (hL : 0<L)
    (hl : 3*x*y<2*(2*q*r)) (hx' : q*r≤x*y) (hy' : 2*r≤3*y)
    (ht : L*(a (2*(2*q*r))*singles 2 q r) ≤ (2*H)*pairs 2 q r) :
    3*L*mult 3 x*amount 3 x y*a r < 8*H*mult 2 q*pairs 3 x y*a y := by
  have h₀ := Nat.mul_lt_mul_of_pos_right (increasing hl) (singles_pos (by decide : 0<2) hq hr)
  have h₁ := (Nat.mul_lt_mul_of_pos_left h₀ hL).trans_le ht
  have h₂ := Nat.mul_le_mul (increasing.monotone hy') (increasing.monotone hx')
  have h₃ := h₁.trans_le (Nat.mul_le_mul_left _
    (show pairs 2 q r ≤ a (2*q)*(a (3*y)*a (x*y)) by
      rw [pairs,mul_assoc]
      exact Nat.mul_le_mul_left _ h₂))
  rw [singles,show a 2=3 by decide,mult_eq 2 q] at h₃
  have h₄ := Nat.mul_lt_mul_of_pos_right h₃
    (Nat.mul_pos (pos _ (show 0<3*x by omega)) (pos _ hy))
  apply Nat.lt_of_mul_lt_mul_right (a:=a q)
  unfold amount singles pairs
  rw [show a 3=4 by decide]
  calc
    _ = 4*(L*(a (3*x*y)*(3*a q*a r))*(mult 3 x*a x*a y)) := by ring
    _ < 4*(2*H*(mult 2 q*a q*(a (3*y)*a (x*y)))*(a (3*x)*a y)) := by
      rw [←mult_eq]
      exact Nat.mul_lt_mul_of_pos_left h₄ (by decide)
    _ = _ := by ring

theorem direct (hq : 0<q) (hr : 0<r) (hL : 0<L)
    (ht : L*(a (2*(2*q*r))*singles 2 q r) ≤ (2*H)*pairs 2 q r) :
    3*L*mult 3 q*mult 3 r*amount 3 q r < 8*H*mult 2 q*mult 2 r*pairs 3 q r := by
  have h₀ := Nat.mul_lt_mul_of_pos_right (increasing
    (show 3*q*r<2*(2*q*r) by rw [mul_assoc 3,mul_assoc 2];have := Nat.mul_pos hq hr;omega))
    (singles_pos (by decide : 0<2) hq hr)
  have h₁ := (Nat.mul_lt_mul_of_pos_left h₀ hL).trans_le ht
  rw [singles,show a 2=3 by decide,pairs,mult_eq 2 q,mult_eq 2 r] at h₁
  have h₂ := Nat.mul_lt_mul_of_pos_right h₁
    (Nat.mul_pos (pos _ (show 0<3*q by omega)) (pos _ (show 0<3*r by omega)))
  apply Nat.lt_of_mul_lt_mul_right (a:=a q*a r)
  unfold amount pairs singles
  rw [show a 3=4 by decide]
  calc
    _ = 4*(L*(a (3*q*r)*(3*a q*a r))*(mult 3 q*a q*(mult 3 r*a r))) := by ring
    _ < 4*(2*H*(mult 2 q*a q*(mult 2 r*a r)*a (q*r))*(a (3*q)*a (3*r))) := by
      rw [←mult_eq,←mult_eq]
      exact Nat.mul_lt_mul_of_pos_left h₂ (by decide)
    _ = _ := by ring

end A211384GrowthTriple
#print axioms A211384GrowthTriple.even_upper
#print axioms A211384GrowthTriple.cross
#print axioms A211384GrowthTriple.direct
