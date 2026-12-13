import A211384ABCPhiCarry
import A211384ABCPhiSmall

/-!
# A near-linear lower bound on the increment at p²

A unit step at p³ with width X=a(p) forces either the exact
product a(p³)=X a(p²) or a(p²)² ≤ a(p³) times the increment at
p². The former requires a unit step at p² as well.
-/

namespace A211384Bridge.Phi
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1
open A211384ABC Filter A211384Composite OAI.NumberTheory.ABC OAI.NumberTheory.ABC.Effective
set_option maxHeartbeats 2400000
set_option exponentiation.threshold 8000

variable {p : ℕ}

theorem short_cube (hp : p.Prime) (hp₀ : 3≤p)
    (hu : a (p^3)=a (p^3-1)+1) (hw : a (p^3)=a (p^3-p)+a p) :
    (a (p^3)=a p*a (p^2) ∧ a (p^2)=a (p^2-1)+1) ∨
      a (p^2)^2 ≤ a (p^3)*(a (p^2)-a (p^2-1)) := by
  have h₀ : 1<p^2 := one_lt_pow₀ hp.one_lt (by decide)
  have h₁ := square_width hp hp₀
  have h₂ := increasing (show p^2-1<p^2 by omega)
  have h₃ := increasing (show p<p^2 by nlinarith)
  have h₄ : a (p^3)-a (p^3-p)=a p := by omega
  have h₅ : a p*a (p^2)≤a (p^3) := by
    rw [pow_succ]
    exact product_lower hu (pow_pos hp.pos 2) (pow_dvd_pow _ (by decide : 2≤3))
      hp hp₀ (by simpa using Nat.pow_sub_one_dvd_pow_sub_one p (one_dvd 3))
  have h₆ : p*(p^2-1)=p^3-p := by rw [Nat.mul_sub,mul_one,←pow_succ']
  have h₇ : p*p^2=p^3 := by ring
  have h₈ := interval h₀ hp.pos (by rw [h₆,h₇,h₄];omega) (by rw [h₆,h₇,h₄];omega)
  rw [h₆,h₇,h₄] at h₈
  rcases h₈ with ⟨h,_⟩|h
  · have h₉ := Nat.le_mul_of_pos_right (a (p^3)) (Nat.sub_pos_of_lt h₂)
    rw [h,mul_comm] at h₉
    have he := le_antisymm h₉ h₅
    have h₁₀ : a (p^2)-a (p^2-1)=1 := by
      apply Nat.eq_of_mul_eq_mul_left (pos _ (pow_pos hp.pos 3))
      rw [h,mul_one,he,mul_comm]
    exact .inl ⟨he,by omega⟩
  exact .inr h

#print axioms short_cube
end A211384Bridge.Phi
