import A211384SuperTriplePlateauMoreGrowth

/-!
# At a large drop a recovered quotient exceeds a fixed power above one fifth

The gain in the exponent absorbs the bounded greedy multiplier.
-/
namespace SuperGrowth.Triple.Plateau
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 Filter
set_option maxHeartbeats 3500000
set_option maxRecDepth 24000

variable {p q r m n d x y h j t E G C i k : ℕ}

open PairWindow
variable {A B : ℕ}

theorem sharpen (hb : 0 < B) (ha : 5*B < 4*A)
    (hs : ∀ᶠ n : ℕ in atTop, ∀ m : ℕ, m^3 ≤ n^2 → a m^A < a (2*n)^B) :
    ∀ᶠ n : ℕ in atTop, ∀ p : ℕ, p.Prime → p ∣ n → n ≤ p^3 →
      Q 2 n = 2 → 2 < Q 2 (n-1) →
      a (2*n)^(6*(A-B)-1) < row n p ^ (6*A) := by
  filter_upwards [hs,eventually_ge_atTop 3,eventually_ge_atTop (4^(6*A))]
    with n hn ht h
  intro p hp hd hw hv hh
  have hl : (n/p)^3 ≤ n^2 := by
    have h₁ := Nat.mul_le_mul_right ((n/p)^3) hw
    rw [←mul_pow, Nat.mul_div_cancel' hd, pow_succ' n 2] at h₁
    exact Nat.le_of_mul_le_mul_left h₁ (by omega)
  have h₁ := two_m ht hv hh
  rw [←(PairWindow.split ht hp hd).1, ←mul_assoc] at h₁
  have h₂ := Nat.pow_le_pow_left h₁ A
  rw [mul_pow] at h₂
  have h₃ : 0 < 4 * row n p :=
    Nat.pos_of_mul_pos_right ((apos (show 0 < 2*n by omega)).trans_le h₁)
  have h₄ := h₂.trans_lt (Nat.mul_lt_mul_of_pos_left (hn _ hl) (pow_pos h₃ _))
  have h₅ : a (2*n)^(A-B) < (4*row n p)^A := by
    apply Nat.lt_of_mul_lt_mul_right (a := a (2*n)^B)
    rw [← pow_add, Nat.sub_add_cancel (by omega : B ≤ A)]
    exact h₄
  have h₆ := Nat.pow_lt_pow_left h₅ (by decide : 6 ≠ 0)
  rw [←pow_mul, ←pow_mul, mul_comm A 6, mul_comm (A-B) 6, mul_pow] at h₆
  have h₇ : 4^(6*A) ≤ a (2*n) :=
    h.trans ((show n ≤ 2*n by omega).trans (increasing.id_le _))
  have h₈ := h₆.trans_le (Nat.mul_le_mul_right _ h₇)
  apply Nat.lt_of_mul_lt_mul_left (a := a (2*n))
  rw [←pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ 6*(A-B))]
  exact h₈

theorem recovered :
    ∃ J K : ℕ, 0 < K ∧ K < 5*J ∧
      ∀ᶠ n : ℕ in atTop, ∀ p : ℕ, p.Prime → p ∣ n → n ≤ p^3 →
        Q 2 n = 2 → 2 < Q 2 (n-1) → a (2*n)^J < row n p ^ K := by
  obtain ⟨A,B,hb,ha,hs⟩ := improvement
  exact ⟨6*(A-B)-1, 6*A,by omega,by omega,sharpen hb ha hs⟩

end SuperGrowth.Triple.Plateau
#print axioms SuperGrowth.Triple.Plateau.recovered
