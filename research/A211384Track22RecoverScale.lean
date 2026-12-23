import A211384Track22RecoverHalf

/-!
# Earlier comparison at three times the half index excludes large scaling factors
-/

namespace A211384Rounding.LastFall

variable {n p q z x y i j u v t b d c k l r s w : ℕ}

open PowerLoss

theorem triple_bridge (h : Prior n) (hx : 0 < x) (hd : 1 < d)
    (hl : x ≤ 3*d) (hs : 6*d ≤ p*x) (hn : 6*d < n) :
    Q 2 d ≤ Q p x := by
  have ht := h 2 3 d ⟨twoPrime,threePrime,.inr (by decide)⟩ hd hn
  have hh := Nat.mul_le_mul ht (term_mono hl)
  rw [quot,show 2*(3*d)=6*d by omega] at hh
  apply Nat.le_of_mul_le_mul_right _ (positive hx)
  rw [quot p x]
  exact hh.trans (term_mono hs)

theorem Miss.below_four (h : Miss n p x w b) (hp : 4 ≤ p) (hn : p*x < n)
    (hl : Q p x ≤ b) (ha : Prior n) (hx : 6 ≤ x) (hi : ¬2 ∣ x ∨ 2 ≤ w) :
    False := by
  let d := x/2+1
  have ht := h.cutoff
  have hd : x < 2*d ∧ 2*d ≤ x+w ∧ 1 < d := by unfold d;omega
  have hh := h.every_divisor hd.1 hd.2.1 (by omega : 0 < d) (by omega) (Nat.dvd_mul_left d 2)
  have hv := Nat.mul_le_mul_right x hp
  have hc : 6*d ≤ p*x := by unfold d;omega
  have ht' := triple_bridge ha (by omega) hd.2.2
    (by unfold d;omega) hc (by omega)
  have hh' := Nat.mul_le_mul_right (a d) (ht'.trans hl)
  rw [quot] at hh'
  have := term_mono hd.1.le
  omega

end A211384Rounding.LastFall

#print axioms A211384Rounding.LastFall.triple_bridge
#print axioms A211384Rounding.LastFall.Miss.below_four
