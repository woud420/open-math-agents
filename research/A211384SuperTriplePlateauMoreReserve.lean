import A211384SuperTriplePlateauMoreProduct

/-!
# A recovered quotient dominates the square root of its prime's term
-/
namespace SuperGrowth.Triple.Plateau
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 Filter
set_option maxHeartbeats 3500000
set_option maxRecDepth 24000

variable {p q r m n d x y h j t E G C i k : ℕ}

open PairWindow
variable {R A B L : ℕ}

theorem cancel (ha : 4^(4*(E+1)) ≤ A)
    (h : (B^2 * a p)^(E+1) < A^(2*E+1)) (hl : A ≤ 4*L*B) :
    A * a p^(2*(E+1)) < L^(4*(E+1)) := by
  have hp : 0 < A := (show 0 < (4:ℕ)^(4*(E+1)) by positivity).trans_le ha
  have h₁ := Nat.pow_lt_pow_left h (by decide : 2 ≠ 0)
  have h₂ := Nat.mul_lt_mul_of_pos_left h₁ (pow_pos hp 2)
  have h₃ : A^(4*(E+1)) ≤ 4^(4*(E+1))*L^(4*(E+1))*B^(4*(E+1)) := by
    simpa only [mul_pow] using Nat.pow_le_pow_left hl (4*(E+1))
  have h₄ := h₃.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ ha))
  apply Nat.lt_of_mul_lt_mul_right (a := B^(4*(E+1)))
  apply Nat.lt_of_mul_lt_mul_left (a := A)
  calc
    _ = A^2*((B^2*a p)^(E+1))^2 := by
      simp only [mul_pow, ←pow_mul]
      rw [show 2*(E+1)*2=4*(E+1) by ring, mul_comm (E+1) 2]
      ring
    _ < _ := h₂
    _ = A^(4*(E+1)) := by rw [←pow_mul, ←pow_add]; congr 1; ring
    _ ≤ _ := h₄.trans_eq (by ring)

theorem reserve (hR : 0 < R) :
    ∃ J : ℕ, 0 < J ∧ ∀ᶠ n : ℕ in atTop, ∀ p : ℕ, p.Prime → p ∣ n →
      n ≤ p^(R+1) → n ≤ (n/p)^(R+1) →
      Q 2 n = 2 → 2 < Q 2 (n-1) → a (2*n) * a p^J < row n p ^ (2*J) := by
  obtain ⟨E,hE,hs⟩ := product hR
  obtain ⟨N,hN⟩ := eventually_atTop.mp hs
  refine ⟨2*(E+1),by omega,?_⟩
  filter_upwards [eventually_gt_atTop (N^(R+1)),eventually_ge_atTop 3,
    eventually_ge_atTop (4^(4*(E+1)))] with n ht hn hg
  intro p hp hd h₁ h₂ hv hw
  have hm : 0 < n/p := Nat.div_pos (Nat.le_of_dvd (by omega) hd) hp.pos
  have hl : N ≤ n/p := le_of_not_gt fun h =>
    (ht.trans_le h₂).not_ge (Nat.pow_le_pow_left h.le _)
  have hy : n/p ≤ p^R := Nat.le_of_mul_le_mul_left
    (by rw [Nat.mul_div_cancel' hd, ←pow_succ']; exact h₁) hp.pos
  have hx : p ≤ (n/p)^R := Nat.le_of_mul_le_mul_right
    (by rw [Nat.mul_div_cancel' hd, ←pow_succ]; exact h₂) hm
  have h := hN _ hl p hy hx
  rw [mul_comm (n/p),Nat.mul_div_cancel' hd] at h
  have hu := two_m hn hv hw
  rw [←(PairWindow.split hn hp hd).1, ←mul_assoc] at hu
  rw [show 2*(2*(E+1))=4*(E+1) by ring]
  exact cancel (hg.trans ((show n ≤ 2*n by omega).trans (increasing.id_le _))) h hu

end SuperGrowth.Triple.Plateau
#print axioms SuperGrowth.Triple.Plateau.reserve
