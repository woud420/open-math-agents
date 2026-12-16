import A211384ShortSevenTwelve

/-!
# Three forced rows between steady prime samples
-/
namespace A211384Short
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy A211384Global A211384Edge A211384Prong
set_option maxHeartbeats 2500000
set_option maxRecDepth 48000

open A211384GreedyTable.Fifth
variable {m : ℕ}

theorem seven_middle (hm : 2^128 ≤ m) (hd : 7∣m) (hp : (a m).Coprime 100)
    (he : ¬Earlier (14*m)) (h₅ : 40*a m < a (5*m)) (h₉ : 240*a m < a (9*m))
    (ht : a (12*m)=320*a m) :
    a (3*m) ≤ 8*a m ∧ 48*a m ≤ a (5*m) ∧ a (10*m)=300*a m := by
  have h₉' : mult 9 m=280 := by
    have hw := seven_dvd hd hp (i:=9) (b:=40) (by decide) (by
      rw [←table_eq (7*9) (by decide) (by decide)]
      decide +kernel)
    have hh := increasing (show 9*m<12*m by omega)
    rw [ht,mult_eq 9 m] at hh
    rw [mult_eq 9 m] at h₉
    have := Nat.lt_of_mul_lt_mul_right hh
    have := Nat.lt_of_mul_lt_mul_right h₉
    omega
  have h₁₀ : mult 10 m=300 := by
    have hw := seven_dvd hd hp (i:=10) (b:=25) (by decide) (by
      rw [←table_eq (7*10) (by decide) (by decide)]
      decide +kernel)
    have hh := increasing (show 10*m<12*m by omega)
    have hh' := increasing (show 9*m<10*m by omega)
    rw [ht,mult_eq 10 m] at hh
    rw [mult_eq 9 m,h₉',mult_eq 10 m] at hh'
    have := Nat.lt_of_mul_lt_mul_right hh
    have := Nat.lt_of_mul_lt_mul_right hh'
    omega
  refine ⟨?_,?_,by rw [mult_eq 10 m,h₁₀]⟩
  · have hw := seven_dvd hd hp (i:=3) (b:=4) (by decide) (by
      rw [←table_eq (7*3) (by decide) (by decide)]
      decide +kernel)
    have hh := seven_transfer (by omega : 0 < m) (by decide : 3∣9)
    rw [h₉'] at hh
    have hg := A211384AP.sixteen_growth (by omega : 200 ≤ 3*m) (by omega) he
    have hv := Nat.mul_le_mul_right (a (3*m)) hg
    rw [←mult_eq,show 4*(3*m)=12*m by omega,ht,mult_eq 3 m,←mul_assoc] at hv
    have h := Nat.le_of_mul_le_mul_right hv (pos _ (by omega : 0 < m))
    rw [mult_eq 3 m]
    refine Nat.mul_le_mul_right _ ?_
    by_contra! h'
    rcases (show mult 3 m=12 ∨ mult 3 m=16 by omega) with hl|hl
    · rw [hl] at hh
      exact (by decide : ¬12∣280) hh
    rw [hl] at hh
    exact (by decide : ¬16∣280) hh
  have hw := seven_dvd hd hp (i:=5) (b:=5) (by decide) (by
    rw [←table_eq (7*5) (by decide) (by decide)]
    decide +kernel)
  have hh := seven_transfer (by omega : 0 < m) (by decide : 5∣10)
  rw [h₁₀] at hh
  rw [mult_eq 5 m] at h₅ ⊢
  have := Nat.lt_of_mul_lt_mul_right h₅
  refine Nat.mul_le_mul_right _ ?_
  by_contra! h'
  rw [show mult 5 m=45 by omega] at hh
  exact (by decide : ¬45∣300) hh

end A211384Short
#print axioms A211384Short.seven_middle
