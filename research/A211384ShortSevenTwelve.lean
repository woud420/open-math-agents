import A211384ShortSevenCost
import A211384APQuarterStrong

/-!
# Grid restrictions above the sevenfold scale
-/
namespace A211384Short
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy A211384Global A211384Edge A211384Prong
set_option maxHeartbeats 2500000
set_option maxRecDepth 48000

open A211384GreedyTable.Fifth
variable {m i j b : ℕ}

theorem seven_transfer (h : 0 < m) (hd : i∣j) : mult i m∣mult j m := by
  have hx := term_dvd (Nat.mul_dvd_mul_right hd m)
  rw [mult_eq i m,mult_eq j m] at hx
  exact Nat.dvd_of_mul_dvd_mul_right (pos _ h) hx

theorem seven_dvd (hm : 7∣m) (hp : (a m).Coprime 100)
    (hb : b∣100^5) (hd : b∣a (7*i)) : b∣mult i m := by
  have h := hd.trans (term_dvd (show 7*i∣i*m by rw [mul_comm];exact Nat.mul_dvd_mul_left i hm))
  rw [mult_eq i m] at h
  exact ((hp.symm.pow_left 5).of_dvd_left hb).dvd_of_dvd_mul_right h

theorem seven_twelve (hm : 2^128 ≤ m) (hd : 7∣m) (hp : (a m).Coprime 100)
    (he : ¬Earlier (14*m)) (hl : a (7*m)=200*a m) (hu : a (14*m)=400*a m) :
    a (12*m)=320*a m ∧ 32*a m ≤ a (4*m) ∧ a (9*m) ≤ 280*a m := by
  have h := seven_dvd hd hp (i:=12) (b:=160) (by decide) (by
    rw [←table_eq (7*12) (by decide) (by decide)]
    decide +kernel)
  have h₁ := increasing (show 7*m<12*m by omega)
  have h₂ := increasing (show 12*m<14*m by omega)
  rw [hl,mult_eq 12 m] at h₁
  rw [hu,mult_eq 12 m] at h₂
  have h₃ := Nat.lt_of_mul_lt_mul_right h₁
  have h₄ := Nat.lt_of_mul_lt_mul_right h₂
  have hv : mult 12 m=320 := by omega
  have hx := mult_eq 12 m
  rw [hv] at hx
  refine ⟨hx,?_,?_⟩
  · have hw := seven_dvd hd hp (i:=4) (b:=8) (by decide) (by
      rw [←table_eq (7*4) (by decide) (by decide)]
      decide +kernel)
    have hh := seven_transfer (by omega : 0 < m) (by decide : 4∣12)
    rw [hv] at hh
    have hg := A211384AP.sixteen_growth (by omega : 200 ≤ m) (by omega) he
    rw [mult_eq 4 m]
    refine Nat.mul_le_mul_right _ ?_
    by_contra! h'
    rw [show mult 4 m=24 by omega] at hh
    exact (by decide : ¬24∣320) hh
  have hw := seven_dvd hd hp (i:=9) (b:=40) (by decide) (by
    rw [←table_eq (7*9) (by decide) (by decide)]
    decide +kernel)
  have hh := increasing (show 9*m<12*m by omega)
  rw [hx,mult_eq 9 m] at hh
  have := Nat.lt_of_mul_lt_mul_right hh
  rw [mult_eq 9 m]
  exact Nat.mul_le_mul_right _ (by omega)

end A211384Short
#print axioms A211384Short.seven_twelve
