import A211384GreedyStride
import A211384GreedySpacing

/-!
# The greedy multiplier is a threshold for the rise at a bad multiple
-/
namespace A211384Greedy
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC
set_option maxHeartbeats 2000000

variable {k d r : ℕ}

theorem aligned_inverse (hk : 2≤k) (hd : 26≤d) (hc : ¬d.Prime)
    (hu : Bad (k*d)) (he : d-1∣k*d-1) (hm : ¬Earlier (k*d)) :
    ∃ z, 1≤z ∧ (a d-a (d-1))*rise k d=z*a (d-1)+1 := by
  have h₀ := Nat.le_mul_of_pos_left d (show 0<k by omega)
  have h₁ : d-1∣(k-1)*d := by
    have h := Nat.dvd_sub he (dvd_refl (d-1))
    rw [Nat.sub_mul,one_mul]
    rwa [show k*d-1-(d-1)=k*d-d by omega] at h
  have h₂ := rise_residue hk (by omega : 1<d) hu (term_dvd he) (term_dvd h₁) dvd_rfl
  have h₃ := increasing (show d-1<d by omega)
  have h₄ : 1<a d-a (d-1) := by
    by_contra! h
    exact hm ⟨d,by nlinarith,by omega,hc,by omega,by omega,by omega⟩
  have h₅ := h₄.trans_le (Nat.le_mul_of_pos_right _ (rise_facts hk (by omega : 1<d)).1)
  obtain ⟨z,hz⟩ := (Nat.modEq_iff_dvd' h₅.le).mp h₂.symm
  rw [mul_comm (a (d-1)) z] at hz
  exact ⟨z,Nat.pos_of_mul_pos_right (show 0<z*a (d-1) by omega),by omega⟩

theorem multiplier_floor (hk : 2≤k) (hd : 26≤d) (hc : ¬d.Prime)
    (hu : Bad (k*d)) (he : d-1∣k*d-1) (hm : ¬Earlier (k*d))
    (hr : a d=r*M d) : r≤rise k d := by
  obtain ⟨z,hz,h⟩ := aligned_inverse hk hd hc hu he hm
  have h₁ := Nat.le_mul_of_pos_left (a (d-1)) hz
  have h₂ := greedy d (by omega)
  have h₃ := Nat.mul_le_mul_right (rise k d) h₂
  by_contra! hh
  have h₄ := Nat.mul_le_mul_left (M d) (show rise k d+1≤r by omega)
  rw [mul_add,mul_one,mul_comm (M d) r] at h₄
  omega

theorem threshold_descent (hk : 2≤k) (hd : 26≤d) (hc : ¬d.Prime)
    (hu : Bad (k*d)) (he : d-1∣k*d-1)
    (hs : rise k d*M d<a d) : Earlier (k*d) := by
  by_contra hm
  have hr := (Nat.div_mul_cancel (modulus_dvd (show 3≤d by omega))).symm
  exact hs.not_ge (hr.le.trans (Nat.mul_le_mul_right _ (multiplier_floor hk hd hc hu he hm hr)))

end A211384Greedy
#print axioms A211384Greedy.aligned_inverse
#print axioms A211384Greedy.multiplier_floor
#print axioms A211384Greedy.threshold_descent
