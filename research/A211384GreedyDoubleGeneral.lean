import A211384GreedyDoubleGap

/-!
# A common divisor of the two doubling quotients for arbitrary bad prime squares
-/
namespace A211384Greedy
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC
set_option maxHeartbeats 2000000


theorem double_general {p c : ℕ} (hp : p.Prime) (hp₀ : 5≤p)
    (hu : Bad (p^2)) (ha : a (p*(p-1))=a (p-1)*(a p*c)) :
    let X := a p
    let Y := a (p-1)
    let H := scale p
    let B := mult 2 p
    let Z := mult 2 (p-1)
    B∣Y*c ∧ Z∣X*H+1 ∧ B.gcd Z∣c*(H+1) ∧
      Z∣(B%Z)*(Y*c/B)*H+c*(H+1) := by
  intro X Y H B Z
  have h₀ : X=Y+1 := OMA.A211384.prime_increment p (by omega) hp
  have h₁ : B∣Y*c := by
    have h : 2∣p-1 := by obtain ⟨t,ht⟩ := hp.odd_of_ne_two (by omega);omega
    have h' := term_dvd (mul_dvd_mul h (dvd_refl p))
    rw [mul_comm (p-1),ha,mult_eq 2 p,mul_comm (a p) c,←mul_assoc] at h'
    exact Nat.dvd_of_mul_dvd_mul_right (pos p hp.pos) h'
  have h₂ : Z∣X*H+1 := by
    have h := term_dvd (overlap_indices hp hp₀).2.2.1
    rw [mult_eq 2 (p-1),mul_comm,(scale_eq hp (by omega) hu).2] at h
    exact Nat.dvd_of_mul_dvd_mul_left (pos (p-1) (by omega)) h
  have h₃ : Z∣B*(Y*c/B)*H+c*(H+1) := by
    rw [Nat.mul_div_cancel' h₁]
    rw [show Y*c*H+c*(H+1)=(X*H+1)*c by rw [h₀];ring]
    exact dvd_mul_of_dvd_left h₂ c
  have h₄ := (Nat.mod_modEq B Z).mul_right (Y*c/B)
  have h₅ := (h₄.mul_right H).add_right (c*(H+1))
  have h₆ := (Nat.gcd_dvd_right B Z).trans h₃
  exact ⟨h₁,h₂,(Nat.dvd_add_right (dvd_mul_of_dvd_left
    (dvd_mul_of_dvd_left (Nat.gcd_dvd_left ..) _) _)).mp h₆,
    Nat.modEq_zero_iff_dvd.mp (h₅.trans h₃.modEq_zero_nat)⟩

#print axioms double_general
end A211384Greedy
