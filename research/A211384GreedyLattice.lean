import A211384GreedyDirect

/-!
# A divisibility alternative using only the two adjacent even terms
-/
namespace A211384Greedy
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC
set_option maxHeartbeats 2000000

def spacing (P Y K W : ℕ) := (K*missing P Y).gcd (W*(P-Y))

theorem spacing_dvd {P Y K W H : ℕ} (hy : Y<P)
    (hv : P∣Y*((Y+1)*H+1)) :
    spacing P Y K W ∣ diff (K*(P-Y)*H) (W*(P-Y)*H+K*(H+1)) := by
  let J := spacing P Y K W
  have h₀ : 0<P := by omega
  have h₁ : J∣K*((Y+1)*H+1) :=
    (Nat.gcd_dvd_left ..).trans (Nat.mul_dvd_mul dvd_rfl ((lift_iff h₀).mp hv))
  have h₂ : J∣K*P*H := by
    apply dvd_mul_of_dvd_left
    apply (Nat.gcd_dvd_left ..).trans
    apply Nat.mul_dvd_mul dvd_rfl
    exact (lift_iff h₀).mp (dvd_mul_left ..)
  have h₃ : J∣W*(P-Y)*H := dvd_mul_of_dvd_left (Nat.gcd_dvd_right ..) _
  have h₄ := h₁.modEq_zero_nat
  have h₅ := h₂.modEq_zero_nat
  have h₆ := h₃.modEq_zero_nat
  have h₇ : K*(P-Y)*H ≡ W*(P-Y)*H+K*(H+1) [MOD J] := by
    have h := h₄.add_left (K*(P-Y)*H)
    rw [add_zero,show K*(P-Y)*H+K*((Y+1)*H+1)=K*P*H+K*(H+1) by zify [hy.le];ring] at h
    exact (h.symm.trans (h₅.add_right _)).trans (h₆.symm.add_right _)
  unfold diff
  rcases le_total (K*(P-Y)*H) (W*(P-Y)*H+K*(H+1)) with h|h
  · rw [Nat.sub_eq_zero_of_le h,zero_add]
    exact (Nat.modEq_iff_dvd' h).mp h₇
  rw [Nat.sub_eq_zero_of_le h,add_zero]
  exact (Nat.modEq_iff_dvd' h).mp h₇.symm

theorem small_spacing {P Y K W H : ℕ} (hy : Y<P)
    (hv : P∣Y*((Y+1)*H+1))
    (hs : diff (K*(P-Y)*H) (W*(P-Y)*H+K*(H+1)) < spacing P Y K W) :
    K*(P-Y)*H=W*(P-Y)*H+K*(H+1) := by
  have hd := spacing_dvd (K:=K) (W:=W) hy hv
  by_contra! h
  exact hs.not_ge (Nat.le_of_dvd (by unfold diff;omega) hd)

theorem exact_limit {D L H : ℕ} (hd : 0<D) (hl : 0<L) (hh : 0<H)
    (he : D*L*H=(D+L)*(H+1)) : H≤5 ∧ H∣D+L := by
  have hd' := denominator hl hd hh (by rw [mul_comm L,add_comm L];exact he)
  have hl' := denominator hd hl hh he
  constructor
  · interval_cases D <;> interval_cases L <;> norm_num at he <;> omega
  have h := dvd_mul_left H (D*L)
  rwa [he,mul_add,mul_one,Nat.dvd_add_right (dvd_mul_left ..)] at h

#print axioms small_spacing
#print axioms exact_limit
end A211384Greedy
