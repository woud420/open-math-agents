import A211384Edge18Space
import A211384GreedySquareWidth

/-!
# A strict earlier binary inequality near a first semiprime crossing
-/
namespace A211384Edge18
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy
open A211384Global A211384Edge A211384Prong A211384GreedyTable.Fifth
open A211384GrowthTriple A211384Short A211384EvenTriple A211384Jump17 Finset
set_option maxHeartbeats 3000000
set_option maxRecDepth 4800
variable {N n p q r d u v z m x y t k C H i B : ℕ}

open A211384Dual18

theorem across_square (hp : p.Prime) (hq : q.Prime) (hl : 3≤p)
    (ho : p<q) (hu : q≤2*p) (hx : p^2≤x) (hy : x≤p*q)
    (hh : a (2*(p*q)) ≤ C * (a p * a q)) : mult 2 x ≤ C^2 := by
  have hs := prime_square_minimum hp hl
  have ht := (prime_square_minimum hq (hl.trans ho.le)).trans
    (increasing.monotone (show q^2 ≤ 2*(p*q) by
      rw [sq,←mul_assoc];exact Nat.mul_le_mul_right _ hu))
  have h₀ : a (2*(p*q)) ≤ C^2 * a (p^2) := by
    apply Nat.le_of_mul_le_mul_right _ (pos _ (Nat.mul_pos (by decide : 0<2) (Nat.mul_pos hp.pos hq.pos)))
    have h₁ := Nat.pow_le_pow_left hh 2
    rw [mul_pow,mul_pow,sq (a (2*(p*q))),←mul_assoc (C^2)] at h₁
    exact h₁.trans (Nat.mul_le_mul (Nat.mul_le_mul_left _ hs) ht)
  have h₁ := (increasing.monotone (Nat.mul_le_mul_left 2 hy)).trans
    (h₀.trans (Nat.mul_le_mul_left _ (increasing.monotone hx)))
  rw [mult_eq 2 x] at h₁
  exact Nat.le_of_mul_le_mul_right h₁ (pos _ ((pow_pos hp.pos 2).trans_le hx))

theorem semi_binary (hp : p.Prime) (hq : q.Prime) (hl : 3≤p)
    (ho : p<q) (hu : q≤2*p) (hh : FirstLow (p*q)) :
    BinaryLoss (2*(p*q)) := by
  have hx := hh.large
  have hw := Nat.mul_le_mul_left p hu
  rw [mul_left_comm,←sq] at hw
  have h₁ := Nat.mul_le_mul_left p (show p+1≤q by omega)
  rw [mul_add,mul_one,←sq] at h₁
  have hp₁ : 451≤p := by
    by_contra! hb
    have := Nat.pow_le_pow_left (show p≤450 by omega) 2
    omega
  obtain ⟨y,hy,hy₀,hy₁,hy₂⟩ := odd_between (k:=225) (x:=p^2) (z:=p*q)
    (by decide) (by omega) (by omega)
  have h₃ := (semi_upper hp hq).trans (Nat.lcm_dvd_mul ..)
  have h₄ := Nat.le_of_dvd (Nat.mul_pos (pos _ hp.pos) (pos _ hq.pos)) h₃
  have h₅ := (three_jump hh.1 hh.2.1 hh.prev).2.2.trans (Nat.mul_le_mul_left 9 h₄)
  have h₆ := across_square hp hq hl ho hu hy₁.le hy₂.le h₅
  have h₇ : mult 2 225=252 := by
    unfold mult
    rw [←table_eq (2*225) (by decide) (by decide),←table_eq 225 (by decide) (by decide)]
    decide +kernel
  have h₈ := before_low hh hy (by omega)
  by_contra h
  have := binary_bound (by decide : 1<225) (by omega : 1<y) (by decide) hy₀ hy₂ h
  rw [h₇] at this
  omega

end A211384Edge18
#print axioms A211384Edge18.across_square
#print axioms A211384Edge18.semi_binary
