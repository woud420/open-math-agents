import A211384TripleSplitGrowth

/-!
# Two large factors in the recovered quotient
-/
namespace A211384Short
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy
open A211384Global A211384Edge A211384Prong A211384GreedyTable.Fifth
set_option maxHeartbeats 5000000
set_option maxRecDepth 48000

namespace AnyJump
open A211384GrowthTriple
variable {p m : ℕ}

theorem split_large (hp : p.Prime) (hp' : 2 < p) (hm : 500 ≤ m) (hv : mult 2 (p*m)=2)
    (he : ¬Decrease (2*(p*m))) (j : ℕ) :
    a (p*m)=M (p*m) ∧
    ∃ b : ℕ, lowerTerms p m 2 2 1 j = missing (mult 2 m) 2 * b ∧
      256 ≤ missing (mult 2 m) 2 ∧ p^2 < b ∧ (p+1)^9 < 39366*b ∧
      mult p (2*m) = missing 2 (mult 2 m) * b := by
  have hl := Nat.mul_lt_mul_of_pos_right hp' (show 0 < m by omega)
  have ha := (reset he (by omega) hv).1
  obtain ⟨b,hb,hb'⟩ := split_recovered hp (by omega) (by decide : 0<2)
    (R:=1) (by rw [one_mul,ha]) hv j
  rw [mul_one] at hb hb'
  have hu : mult p (2*m) ≤ 2*b := by
    rw [hb']
    exact Nat.mul_le_mul_right _ (Nat.div_le_self ..)
  have hd := double_floor (small he) hm (by omega)
  have h₀ := double_floor (small he) (n:=2*m) (by omega) (by omega)
  have h₁ := Nat.mul_le_mul_right (a (2*m)) h₀
  rw [←mult_eq] at h₁
  have h₂ : p*(2*m)=2*(p*m) := mul_left_comm ..
  have h₃ := increasing (show 2*(2*m)<p*(2*m) by omega)
  rw [mult_eq p] at h₃
  have h₄ : 512 < mult p (2*m) := Nat.lt_of_mul_lt_mul_right (h₁.trans_lt h₃)
  have h₅ := ninth he hp' (m:=2*m) (by omega) h₂.le
  rw [mult_eq p,←mul_assoc] at h₅
  have h₆ := Nat.lt_of_mul_lt_mul_right h₅
  refine ⟨ha,b,hb,?_,?_,by omega,hb'⟩
  · have h : (mult 2 m).gcd 2 * missing (mult 2 m) 2 = mult 2 m :=
      Nat.mul_div_cancel' (Nat.gcd_dvd_left ..)
    have hh := Nat.mul_le_mul_right (missing (mult 2 m) 2)
      (Nat.le_of_dvd (by decide : 0<2) (Nat.gcd_dvd_right (mult 2 m) 2))
    omega
  by_cases h : p ≤ 16
  · have := Nat.pow_le_pow_left h 2;omega
  have ht : 39366 * p^2 ≤ (p+1)^9 := by
    calc
      _ ≤ p^7*p^2 := Nat.mul_le_mul_right _ ((by decide : 39366 ≤ 17^7).trans
        (Nat.pow_le_pow_left (by omega) 7))
      _ = p^9 := by ring
      _ ≤ _ := Nat.pow_le_pow_left (by omega) 9
  omega

end AnyJump

end A211384Short
#print axioms A211384Short.AnyJump.split_large
