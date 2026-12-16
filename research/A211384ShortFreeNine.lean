import A211384APQuarterStrong
import A211384ShortModulus

/-!
# Only 120 can occur below 160 on nine steady rows
-/
namespace A211384Short
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy
open A211384Global A211384Edge A211384Prong A211384GreedyTable.Fifth
set_option maxHeartbeats 5000000
set_option maxRecDepth 48000

variable {n m t N : ℕ}

theorem four_eighteen (hm : 200 ≤ m) (hn : 4*m≤N) (he : ¬Earlier N) :
    18 ≤ mult 4 m := by
  have h₀ := A211384AP.sixteen_growth hm hn he
  by_contra! h
  have h₁ : mult 4 m = 17 := by omega
  have h₂ : mult 2 (2*m)*mult 2 m = 17 := by
    apply Nat.eq_of_mul_eq_mul_right (pos m (by omega))
    rw [mul_assoc,←mult_eq,←mult_eq,show 2*(2*m)=4*m by omega,mult_eq 4 m,h₁]
  have h₃ := mult_lower (by omega : 0 < m) 2
  have h₄ := mult_lower (by omega : 0 < 2*m) 2
  have h₅ : mult 2 m ∣ 17 := h₂ ▸ dvd_mul_left _ _
  rcases (Nat.dvd_prime (by decide : Nat.Prime 17)).mp h₅ with h|h
  · omega
  rw [h] at h₂
  omega

theorem free_nine (g : Grid t 9) (hu : 9*t≤N) (he : ¬Earlier N)
    (hb : mult 9 t<160) : mult 9 t=120 ∧ mult 4 t=18 ∧ mult 3 t=12 ∧
      (mult 2 t=3 ∨ mult 2 t=6) := by
  have h₀ := (show 200≤2^128 by decide).trans g.1
  have h₁ := four_eighteen (m:=t) h₀ (by omega) he
  have h₂ := two_ninth (m:=4*t) (n:=9*t) (by have := g.1;omega) (by omega) hu he
  rw [mult_eq 4 t,mult_eq 9 t,←mul_assoc] at h₂
  have h₃ := Nat.lt_of_mul_lt_mul_right h₂
  have h₄ := (g.short (by decide : 4≤9)).dvd (by decide)
  rw [show a 4=6 by decide] at h₄
  have h₅ := g.dvd (by decide)
  rw [show a 9=20 by decide +kernel] at h₅
  have h₆ := (g.short (by decide : 3≤9)).dvd (by decide)
  rw [show a 3=4 by decide] at h₆
  have h₇ := (g.short (by decide : 4≤9)).lt (by decide : 3<4)
  have h₈ := g.transfer (by decide : 3∣9)
  have h₉ := A211384AP.Three.triple_growth (m:=t) (by have := g.1;omega) (by omega) he
  have h₁₀ : mult 4 t=18 := by omega
  have h₁₁ : mult 9 t=120 ∧ mult 3 t=12 := by
    have h := no_eight g
    rcases (show mult 3 t=8 ∨ mult 3 t=12 ∨ mult 3 t=16 by omega) with e|e|e <;>
      rw [e] at h₈ <;> first | omega | exact (h e (by omega)).elim
  have h₁₂ := nine_versus_two g
  have h₁₃ := prime_multiple g.2.1 (by omega)
  have h₁₄ := mult_lower g.2.1.pos 2
  exact ⟨h₁₁.1,h₁₀,h₁₁.2,by omega⟩

end A211384Short
#print axioms A211384Short.four_eighteen
#print axioms A211384Short.free_nine
