import A211384GreedyOrbit

/-!
# An exact power of two in the odd-coefficient case
-/
namespace A211384Greedy
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC
set_option maxHeartbeats 2000000


theorem odd_cancel {u v : ℤ} {t : ℕ} (hu : ¬2∣u) (h : (2:ℤ)^t∣v*u) :
    (2:ℤ)^t∣v := by
  have hc : IsCoprime (2:ℤ) u := (by norm_num : Prime (2:ℤ)).coprime_iff_not_dvd.mpr hu
  exact (show IsCoprime ((2:ℤ)^t) u from hc.pow_left).dvd_of_dvd_mul_right h

theorem odd_pair {L E P : ℤ} (hp : P%2=1) (he : E%2=1)
    (h : L^2+4*E^2-P*L*E-6*L-12*E+8=0) :
    (L%2=1 ∧ ∀ t : ℕ, (2:ℤ)^(t+2)∣P*E+6-L ↔ (2:ℤ)^t∣E-1) ∨
    (L%2=0 ∧ ∀ t : ℕ, (2:ℤ)^(t+2)∣L ↔ (2:ℤ)^t∣E-1) := by
  have h₀ : L*(P*E+6-L)=4*((E-1)*(E-2)) := by linear_combination -h
  have h₁ (t : ℕ) : (2:ℤ)^(t+2)∣L*(P*E+6-L) ↔ (2:ℤ)^t∣E-1 := by
    rw [h₀,pow_add,mul_comm ((2:ℤ)^t),show (2:ℤ)^2=4 by norm_num,
      mul_dvd_mul_iff_left (by norm_num : (4:ℤ)≠0)]
    exact ⟨odd_cancel (by omega),fun h' => dvd_mul_of_dvd_left h' _⟩
  by_cases h₂ : L%2=1
  · left
    refine ⟨h₂,fun t => ?_⟩
    rw [←h₁,mul_comm L]
    exact ⟨fun h' => dvd_mul_of_dvd_left h' _,odd_cancel (by omega)⟩
  have h₃ : P*E%2=1 := by rw [Int.mul_emod,hp,he];decide
  right
  refine ⟨by omega,fun t => ?_⟩
  rw [←h₁]
  exact ⟨fun h' => dvd_mul_of_dvd_left h' _,odd_cancel (by omega)⟩

#print axioms odd_pair
end A211384Greedy
