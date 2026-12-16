import A211384SuperTriplePlateauBridge

/-!
# Uniform power growth between a prime square and the next cubic scale

For A=a(p²), U=a(p²)-a(p²−1) and D=a(p²(p+1)) we have A³ < U D².
Use the common multiples p²(p+1) and p(p²−1), both divisible by p(p+1).
-/
namespace SuperGrowth.Triple.Plateau
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 Filter
set_option maxHeartbeats 3500000
set_option maxRecDepth 24000

variable {p q r m n d x y h j t E G C i k : ℕ}

theorem advance {A B C D U : ℕ} (ha : 0 < A) (hu : A ≤ B + U)
    (h₁ : A ≤ C) (h₂ : C < D) (h₃ : 0 < U)
    (hb : A * B * C ≤ U * D * (D - C)) :
    A^3 < U * D^2 := by
  have hx : A * A < D * C := Nat.mul_lt_mul_of_lt_of_le (h₁.trans_lt h₂) h₁ (ha.trans_le h₁)
  calc
    _ = A * A * A := by ring
    _ ≤ A * A * (B + U) := Nat.mul_le_mul_left _ hu
    _ = A * B * A + U * (A * A) := by ring
    _ < U * D * (D - C) + U * (D * C) :=
      Nat.add_lt_add_of_le_of_lt ((Nat.mul_le_mul_left _ h₁).trans hb)
        (Nat.mul_lt_mul_of_pos_left hx h₃)
    _ = U * D^2 := by rw [Nat.mul_sub, ← mul_assoc U D C, Nat.sub_add_cancel
        (Nat.mul_le_mul_left (U*D) h₂.le)]; ring

theorem cubic (hp : p.Prime) (ht : 3 ≤ p) :
    a (p^2)^3 < (a (p^2) - a (p^2-1)) * a (p^2*(p+1))^2 := by
  have h₁ : 0 < p^2-1 := by
    have : 3 ≤ p^2 := by nlinarith
    omega
  have h₂ : p^2-1 < p^2 := by omega
  have hl : p*(p^2-1) < p^2*(p+1) := by
    apply lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left h₂ hp.pos)
    rw [mul_comm p]; exact Nat.mul_le_mul_left _ (by omega)
  have he : p*(p+1) ∣ p*(p^2-1) :=
    Nat.mul_dvd_mul_left p ⟨p-1,by
      rw [Nat.mul_sub, Nat.mul_one]
      apply Nat.sub_eq_of_eq_add
      have := Nat.sub_add_cancel (show 1 ≤ p^2 by omega)
      nlinarith [Nat.sub_add_cancel (show p+1 ≤ (p+1)*p by nlinarith)]⟩
  have h := bridge (by positivity : 0 < p*(p+1)) (Nat.mul_pos hp.pos h₁) hl
    (dvd_mul_right (p^2) (p+1)) (show p*(p+1) ∣ p^2*(p+1) by
      exact Nat.mul_dvd_mul_right (dvd_pow_self _ (by decide)) _)
    (dvd_mul_left (p^2-1) p) he (pow_pos hp.pos 2)
  have ha := increasing h₂
  refine advance (B := a (p^2-1)) (C := a (p*(p+1))) (apos (pow_pos hp.pos 2))
    (by omega) (increasing.monotone (by nlinarith)) (increasing (by gcongr; nlinarith))
    (by omega) ?_
  exact h.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (gap hp ht).1))

theorem fifth (hp : p.Prime) (ht : 3 ≤ p) :
    a (p^2)^5 < a (p^2*(p+1))^4 := by
  have hl := (cubic hp ht).trans_le (Nat.mul_le_mul_right _ (gap hp ht).2)
  have hs := Nat.pow_lt_pow_left hl (by decide : 2 ≠ 0)
  rw [mul_pow, ←pow_mul, ←pow_mul] at hs
  have h' := hs.trans_le (Nat.mul_le_mul_right _ (square ht hp))
  rw [show a (p^2) ^ (3*2) = a (p^2) * a (p^2)^5 by ring] at h'
  exact Nat.lt_of_mul_lt_mul_left h'

end SuperGrowth.Triple.Plateau
#print axioms SuperGrowth.Triple.Plateau.cubic
#print axioms SuperGrowth.Triple.Plateau.fifth
