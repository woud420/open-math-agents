import A211384TightCover
import A211384BoxProducts

/-!
# An improved explicit cutoff for strict growth at prime squares

At p ≥ 10^96, the square or the final width exceeds the scale
given by the term at ⌊32p/25⌋−1. For prime p the coprime factors
at p and p−1 give strict growth.
-/

namespace A211384Tight
open SuperGrowth OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1
set_option exponentiation.threshold 700

theorem growth {p m : ℕ} (hp : 10^96 ≤ p) (hm : 25*m < 32*p) :
    a m^2 < a (p^2) ∨ a m < a (p^2)-a (p*(p-1)) := by
  have hl : Large p := by unfold Large;exact_mod_cast hp
  have h₀ := hl.size
  obtain ⟨t,u,v,w,ht,hu,hv,hw,h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈,
    h₉,h₁₀,h₁₁,h₁₂,h₁₃,h₁₄,h₁₅⟩ := four hl
  exact A211384Box.offsets (by omega) (increasing.monotone (by omega))
    ht hu hv hw (by omega) h₂ h₃ h₄ h₅ h₆ h₇ h₈ h₉ h₁₀ h₁₁ h₁₂ h₁₃ h₁₄ h₁₅

theorem prime_square {p : ℕ} (hp : 10^96 ≤ p) (hprime : p.Prime) :
    a p^2 < a (p^2) := by
  have hp₀ : 3 ≤ p := (show 3 ≤ 10 by decide).trans
    ((Nat.le_self_pow (by decide : 96≠0) _).trans hp)
  rcases growth hp (by omega : 25*p<32*p) with h|h
  · exact h
  have h₀ : a p*a (p-1) ≤ a (p*(p-1)) := by
    rw [mul_comm p]
    exact Nat.le_of_dvd ((Nat.zero_le _).trans_lt (increasing
      (Nat.mul_pos (by omega : 0<p-1) hprime.pos)))
      (A211384BoxProducts.product_dvd hp₀ hprime (dvd_refl _))
  rw [show a p ^ 2 = a p*a (p-1)+a p by
    nth_rw 1 [sq];nth_rw 2 [OMA.A211384.prime_increment p hp₀ hprime]
    rw [mul_add,mul_one]]
  omega

end A211384Tight

#print axioms A211384Tight.growth
#print axioms A211384Tight.prime_square
