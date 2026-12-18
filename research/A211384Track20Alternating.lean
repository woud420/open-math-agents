import A211384Track20Orbit

/-!
# The alternating residue of an odd geometric sum
-/
namespace A211384Track20
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy
open A211384Global A211384Edge A211384Prong A211384GreedyTable.Fifth
open A211384GrowthTriple A211384Short A211384EvenTriple A211384Jump17 Finset
open A211384Dual18 A211384Edge18
set_option maxHeartbeats 25000000
set_option maxRecDepth 48000
variable {N n p q r d u v z m x y t k C H i B : ℕ}

open A211384Bit19
variable {R J E : ℕ}

theorem series_odd (hJ : J%2=1) :
    series R J ≡ 1 [MOD R+1] := by
  obtain ⟨i,hi⟩ := (show 2∣J-1 by omega)
  rw [show J=2*i+1 by omega]
  clear hJ hi
  induction i with
  | zero => simp [series,Nat.ModEq]
  | succ i ih =>
    rw [show 2*(i+1)+1=2*i+1+1+1 by omega,series,sum_range_succ,sum_range_succ,
      pow_succ R (2*i+1),add_assoc,←mul_one_add,mul_comm _ (1+R),add_comm 1 R]
    simpa only [add_zero,series] using ih.add
      (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_right (R+1) (R^(2*i+1))))

theorem square_series (hR : 1<R) :
    (R+1)*series (R^2) J=(R^J+1)*series R J := by
  have he (t : ℕ) : (R^t+1)*(R^t-1)=(R^t)^2-1 := by
    simpa using (Nat.pow_two_sub_pow_two (R^t) 1).symm
  apply Nat.eq_of_mul_eq_mul_right (by omega : 0<R-1)
  rw [mul_comm (R+1),mul_assoc,show (R+1)*(R-1)=R^2-1 by simpa using he 1,
    series,geom_sum_mul_of_one_le (Nat.pow_pos (by omega : 0<R) : 1≤R^2),
    mul_assoc,series,geom_sum_mul_of_one_le (by omega : 1≤R),he,←pow_mul,
    mul_comm 2, pow_mul]

theorem series_div (hR : 1<R) (hJ : J%2=1) :
    R^J+1∣series (R^2) J*t ↔ R+1∣t := by
  rw [←Nat.mul_dvd_mul_iff_left (Nat.succ_pos R),←mul_assoc, square_series hR,
    mul_assoc,mul_comm (R+1),Nat.mul_dvd_mul_iff_left (Nat.succ_pos _)]
  have h := (series_odd (R:=R) hJ).mul_right t
  rw [one_mul] at h
  exact h.dvd_iff dvd_rfl

end A211384Track20
#print axioms A211384Track20.series_odd
#print axioms A211384Track20.square_series
#print axioms A211384Track20.series_div
