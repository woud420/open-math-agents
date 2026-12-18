import A211384Track20Alternating

/-!
# An exact divisibility criterion for a geometric block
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

theorem periodic_iff (hR : 1<R) (hJ : J%2=1) (hE : 0<E) (hc : J.Coprime E) :
    R^J+1∣series ((R^2)^E) t ↔ J*(R+1)∣t := by
  have hp : 0<R := by omega
  have hj : 0<J := by omega
  have ho : J.Coprime 2 := Nat.coprime_two_right.mpr (Nat.odd_iff.mpr hJ)
  have h₂ : (R^2)^J ≡ 1 [MOD R^J+1] := by
    rw [←pow_mul,mul_comm,pow_mul]
    apply Nat.ModEq.symm
    apply (Nat.modEq_iff_dvd' (Nat.pow_pos (Nat.pow_pos hp))).mpr
    rw [show (R^J)^2-1=(R^J+1)*(R^J-1) by simpa using Nat.pow_two_sub_pow_two (R^J) 1]
    exact dvd_mul_right ..
  have h₀ := one_lt_pow₀ hR (by decide : (2:ℕ)≠0)
  have h₁ := one_lt_pow₀ h₀ hE.ne'
  have hh (b : ℕ) : R^J+1∣series ((R^2)^E) (J*b) ↔ R+1∣b :=
    ((series_repeat (t:=b) hj hc h₂ h₁).dvd_iff dvd_rfl).trans (series_div hR hJ)
  constructor
  · intro hv
    have ha := dvd_mul_of_dvd_left hv ((R^2)^E-1)
    rw [series,geom_sum_mul_of_one_le h₁.le,←pow_mul,←pow_mul] at ha
    have hb : R^J+1∣R^(2*(E*t)+J)+1 := by
      rw [pow_add]
      have hm := ((Nat.modEq_iff_dvd' (Nat.pow_pos hp)).mpr ha).mul_right (R^J)
      rw [show Nat.succ 0=1 by rfl,one_mul] at hm
      exact ((hm.add_right 1).dvd_iff dvd_rfl).mp dvd_rfl
    have hd := minus_plus (i:=J) hp (show (2*(E*t)+J)%2=1 by omega)
      (show R^J+1∣R^(2*J)-1 by
        rw [mul_comm,pow_mul,show (R^J)^2-1=(R^J+1)*(R^J-1) by
          simpa using Nat.pow_two_sub_pow_two (R^J) 1]
        exact dvd_mul_right ..) hb
    have hm := (Nat.pow_le_pow_iff_right hR).mp
      (Nat.le_of_succ_le_succ (Nat.le_of_dvd (Nat.succ_pos _) hd))
    have h₃ := Nat.gcd_dvd_right J (2*(E*t)+J)
    rw [le_antisymm (Nat.gcd_le_left _ hj) hm] at h₃
    obtain ⟨b,rfl⟩ := hc.dvd_of_dvd_mul_left
      (ho.dvd_of_dvd_mul_left ((Nat.dvd_add_left dvd_rfl).mp h₃))
    exact Nat.mul_dvd_mul_left _ ((hh b).mp hv)
  rintro ⟨b,rfl⟩
  rw [mul_assoc J]
  exact (hh _).mpr (dvd_mul_right ..)

end A211384Track20
#print axioms A211384Track20.periodic_iff
