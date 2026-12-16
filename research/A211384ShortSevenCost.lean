import A211384ShortSevenFloor
import A211384ShortNinthGrowth

/-!
# Excluding exact resets and forcing the double at forty-nine times a prime
-/
namespace A211384Short
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy A211384Global A211384Edge A211384Prong
set_option maxHeartbeats 2500000
set_option maxRecDepth 48000

open A211384GreedyTable.Fifth A211384Universal.Budget

variable {q : ℕ}

theorem seven_reset (hq : q.Prime) (hv : mult 2 (49*q)=2)
    (he : ¬Earlier (98*q)) (ha : a (49*q)=M (49*q)) : False := by
  have := hq.two_le
  have hc : Cut 7 2 (7^1*q) 1 2 100 := Cut.at_power (t:=0) (by decide) hq (by
    rw [pow_zero,mul_one,pow_one]
    unfold mult
    rw [←table_eq (7*7) (by decide) (by decide),←table_eq 7 (by decide) (by decide)]
    decide +kernel)
  rw [show 49*q=7*(7^1*q) by omega] at hv ha
  have h₀ := seven_floor (by omega) hv (by rwa [show 14*(7^1*q)=98*q by omega])
  have h₁ := hc.dvd (by decide) (by omega) (by omega) (by decide) (by decide)
    (by simpa using ha) hv
  have := Nat.le_of_dvd (by decide : 0<1*100) h₁
  omega

theorem seven_exact (hq : q.Prime) (hv : mult 2 (49*q)=2)
    (hw : 2 < mult 2 (49*q-1)) (he : ¬Earlier (98*q)) :
    M (49*q)=100*a (7*q) ∧ a (49*q)=200*a (7*q) ∧ mult 2 (49*q-1)=3 ∧
    (a (7*q)).Coprime 100 := by
  have := hq.two_le
  obtain ⟨ha,hh,_,_⟩ := (sharp_drop (by omega) hv hw).2.resolve_left (seven_reset hq hv he)
  have ht : TwoBases 7 q 7 := by simpa using raised (by decide : Nat.Prime 7) hq 1
  have hl := top_eq ht
  have hd := top_dvd 7 q 7
  have hg : mult 7 7=100 := by
    unfold mult
    rw [←table_eq (7*7) (by decide) (by decide),←table_eq 7 (by decide) (by decide)]
    decide +kernel
  rw [hg] at hd
  rw [show 7*q*7=49*q by omega,show q*7=7*q by omega] at hl
  have hf := seven_floor (m:=7*q) (by omega)
    (by rwa [show 7*(7*q)=49*q by omega]) (by rwa [show 14*(7*q)=98*q by omega])
  have h₁ := Nat.mul_lt_mul_of_pos_right hf (pos _ (show 0<7*q by omega))
  rw [←mult_eq,show 7*(7*q)=49*q by omega,ha,hl,←mul_assoc] at h₁
  have h₂ := Nat.lt_of_mul_lt_mul_right h₁
  have h₃ : top 7 q 7=100 := by
    obtain ⟨b,hb⟩ := hd
    rcases lt_trichotomy b 1 with h|h|h
    · rw [show b=0 by omega] at hb
      omega
    · rw [h,mul_one] at hb
      exact hb.symm
    have h' := Nat.mul_le_mul_left (top 7 q 7) (show 2≤b by omega)
    omega
  rw [h₃] at hl
  refine ⟨hl,by omega,hh,?_⟩
  unfold top missing at h₃
  rw [hg] at h₃
  have h₄ : Nat.Coprime 100 (mult q 7) := by
    have hx := Nat.mul_div_cancel' (Nat.gcd_dvd_left 100 (mult q 7))
    rw [h₃] at hx
    unfold Nat.Coprime
    omega
  rw [show 7*q=q*7 by omega,mult_eq q 7,show a 7=13 by decide +kernel]
  exact h₄.symm.mul_left (by decide)

end A211384Short
#print axioms A211384Short.seven_reset
#print axioms A211384Short.seven_exact
