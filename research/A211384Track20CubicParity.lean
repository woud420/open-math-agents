import A211384Track20CubicRight

/-!
# Parity prevents vanishing on the second side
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
variable {G h W Y F A b c f U S V X : ℕ}
variable {R : ℕ} {σ : ℤ}

namespace Eighth
variable (a : Eighth A U S W G c m R σ)
include a

theorem cubic_odd (hu : U=S*V) :
    σ*A*V*c*((m:ℤ)-V*c^2)-(m:ℤ)^2≠0 := by
  obtain ⟨i,hi⟩ := a.pa
  have ha := a.ha
  have h₀ : 2∣A := by
    rw [hi] at ha ⊢
    exact dvd_pow_self 2 (by intro h;rw [h,pow_zero] at ha;omega)
  have h₁ : 2∣S := by rw [a.hs];exact dvd_mul_of_dvd_left (dvd_pow h₀ (by decide : 2≠0)) _
  have h₂ := a.ht 2 h₁ (by rw [hu];exact dvd_mul_of_dvd_left h₁ _)
  have h₃ : ¬2∣m := fun h => by
    have := dvd_mul_of_dvd_right h (c^2)
    omega
  intro h
  have h₄ := sub_eq_zero.mp h
  have h₅ : (2:ℤ)∣(m:ℤ)^2 := by
    rw [←h₄]
    have h₆ : (2:ℤ)∣A := by exact_mod_cast h₀
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
      (dvd_mul_of_dvd_right h₆ _) _) _) _
  exact h₃ (Nat.prime_two.dvd_of_dvd_pow (show 2∣m^2 by exact_mod_cast h₅))

theorem cubic_left_limit (hu : U=S*V) (hq : 1+c^2*m=S*q) :
    S≤q+2*m+c^2*V+A*c*V := by
  have h₀ := a.divided hu hq
  have h₁ := a.cubic_odd hu
  have h₂ := a.hσ
  have h₃ : σ=1 ∨ σ= -1 := by
    have : (σ-1)*(σ+1)=0 := by linarith only [h₂]
    rcases mul_eq_zero.mp this with h|h <;> omega
  have h₄ : (S:ℤ)≤q+2*m+c^2*V+A*c*V := by
    rcases lt_or_gt_of_ne h₁ with h|h
    · have h₅ := mul_le_mul_of_nonneg_left
        (show σ*A*V*c*((m:ℤ)-V*c^2)-(m:ℤ)^2≤ -1 by omega) (show 0≤(S:ℤ) by positivity)
      rcases h₃ with hs|hs <;> rw [hs] at h₀ h₅ <;>
        linarith only [h₀,h₅,show 0≤(A:ℤ)*c*V by positivity,show 0≤(q:ℤ) by positivity,
          show 0≤(c:ℤ)^2*V by positivity]
    have h₅ := mul_le_mul_of_nonneg_left
      (show 1≤σ*A*V*c*((m:ℤ)-V*c^2)-(m:ℤ)^2 by omega) (show 0≤(S:ℤ) by positivity)
    rcases h₃ with hs|hs <;> rw [hs] at h₀ h₅ <;>
      linarith only [h₀,h₅,show 0≤(A:ℤ)*c*V by positivity,show 0≤(m:ℤ) by positivity]
  exact_mod_cast h₄

end Eighth

end A211384Track20
#print axioms A211384Track20.Eighth.cubic_odd
#print axioms A211384Track20.Eighth.cubic_left_limit
