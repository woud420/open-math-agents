import A211384ShortSquareAll

/-!
# Eliminating the lower cutoff on the complementary divisor
-/
namespace A211384Short
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy
open A211384Global A211384Edge A211384Prong A211384GreedyTable.Fifth
set_option maxHeartbeats 5000000
set_option maxRecDepth 48000

variable {m h N : ℕ}

private theorem piece {i j : ℕ} (hl : i≤ m) (hu : m≤j)
    (hb : 1024*600^11*table5 j^5 < 4166*i^11*4593456000^5)
    (hj : 1 ≤ j) (hj' : j ≤ 2500000) (hh : 4166≤h) :
    1024*600^11*a m^5 < h*m^11*4593456000^5 := by
  rw [table_eq j hj hj'] at hb
  exact (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (increasing.monotone hu) 5)).trans_lt
    (hb.trans_le (Nat.mul_le_mul_right _ (Nat.mul_le_mul hh (Nat.pow_le_pow_left hl 11))))

private theorem small_table (hm : 0 < m) (hm' : m ≤ 600) (hh : 4166≤h) :
    1024*600^11*a m^5 < h*m^11*a 600^5 := by
  rw [show a 600=4593456000 by rw [←table_eq 600 (by decide) (by decide)];decide +kernel]
  by_cases h₁ : m ≤ 63
  · exact piece hm h₁ (by decide +kernel) (by decide) (by decide) hh
  by_cases h₂ : m ≤ 345
  · exact piece (by omega : 64 ≤ m) h₂ (by decide +kernel) (by decide) (by decide) hh
  by_cases h₃ : m ≤ 533
  · exact piece (by omega : 346 ≤ m) h₃ (by decide +kernel) (by decide) (by decide) hh
  exact piece (by omega : 534 ≤ m) hm' (by decide +kernel) (by decide) (by decide) hh

private theorem transfer_power {x y z : ℕ}
    (hh : 0<h) (hl : 1024*600^11*x^5 < h*m^11*y^5)
    (hu : (10*(2*(h*m)))^11*y^5 ≤ (20*600)^11*z^5) :
    4*h^2*x < z := by
  have hs : (20*600)^11*(4*h^2*x)^5 < (20*600)^11*z^5 := by
    calc
      _ = (20^11*h^10)*(1024*600^11*x^5) := by ring
      _ < (20^11*h^10)*(h*m^11*y^5) := Nat.mul_lt_mul_of_pos_left hl (by positivity)
      _ = (10*(2*(h*m)))^11*y^5 := by ring
      _ ≤ _ := hu
  exact lt_of_not_ge fun h => (Nat.lt_of_mul_lt_mul_left hs).not_ge (Nat.pow_le_pow_left h 5)

theorem small_square_drop (hm : 0 < m) (hm' : m ≤ 600) (hd : 7 ≤ h*m)
    (hv : mult 2 (h*m)=2) (he : ¬Earlier (2*(h*m))) : 2*h^2 < mult h m := by
  have ht := low_double hd hv
  have hh : 4166 ≤ h := by
    by_contra! h
    have := Nat.mul_le_mul h.le hm'
    omega
  have hs := A211384AP.superquadratic (m:=600) le_rfl (by omega) le_rfl he
  have h₁ := transfer_power (by omega : 0<h) (small_table hm hm' hh) hs
  rw [mult_eq 2 (h*m),hv,mult_eq h m] at h₁
  suffices 2*h^2*a m < mult h m*a m from Nat.lt_of_mul_lt_mul_right this
  rw [mul_assoc]
  rw [mul_assoc] at h₁
  omega

end A211384Short
#print axioms A211384Short.small_square_drop
