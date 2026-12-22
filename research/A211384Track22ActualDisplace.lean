import A211384Track22ActualUniversal

/-!
# A cap on every earlier doubling quotient paid for at a single endpoint
-/

namespace A211384Rounding.LastFall

variable {n p q z x y i j u v t b d c k l r s w : ℕ}

theorem FirstTilt.allowance (h : FirstTilt n z (2*z) y) (hy : 3*z < y)
    (hb : 1 < b) (ht : 3*b < y)
    (hi : Q 2 b * modulus y ≤ a y) : Q 2 b ≤ Q 2 y := by
  have hn := (h.binary hy).1
  have hu := h.binary_pre hb (by omega : 3*b ≤ y-1) (by omega)
  exact Nat.le_of_not_gt fun hd =>
    hi.not_gt (crossing_limit (by decide : 0 < 2) (by omega) hu hd)

theorem FirstTilt.farther (h : FirstTilt n z (2*z) y) (hy : 3*z < y)
    (hb : 1 < b) (ht : 3*b ≤ t) (hl : 2*t ≤ y)
    (hm : modulus y ≤ a t) : Q 2 b ≤ Q 2 y := by
  have hn := (h.binary hy).1
  have hh := Nat.mul_le_mul (h.binary_pre hb ht (by omega)) hm
  rw [quot] at hh
  exact h.allowance hy hb (by omega) (hh.trans (term_mono hl))

theorem FirstTilt.below_quarter (h : FirstTilt n z (2*z) y) (hy : 3*z < y)
    (hb : 1 < b) (ht : 4*b ≤ y) (hl : 150 ≤ b) (hm : modulus y ≤ 24*a b) :
    Q 2 b ≤ Q 2 y := by
  have hn := (h.binary hy).1
  apply h.allowance hy hb (by omega)
  have hh := h.by_two (by omega : 150 ≤ 2*b) (by omega)
  have hi := Nat.mul_le_mul_left (Q 2 b) hm
  rw [Nat.mul_left_comm (Q _ _),quot] at hi
  exact (hi.trans hh).trans (term_mono (by omega))

theorem FirstTilt.above_quarter (h : FirstTilt n z (2*z) y) (hy : 3*z < y)
    (hp : 5 ≤ p) (hu : p ≤ 7) (hq : 150 ≤ q) (he : p*q=y)
    (hm : modulus y ≤ a p*a q) (hb : 1 < b) (ht : 4*b ≤ y)
    (hw : 6*b ≤ y ∨ q ≤ b) : Q 2 b ≤ Q 2 y := by
  have ha := term_mono hu
  rw [show a 7=13 by decide] at ha
  have hs := Nat.mul_le_mul_right q hp
  have hn := (h.binary hy).1
  rcases hw with h6|hh
  · have hi := (hm.trans (Nat.mul_le_mul_right _ (by omega : a p ≤ 24))).trans
      (h.by_two hq (by omega))
    exact h.farther hy hb (le_max_left (3*b) (2*q)) (by omega)
      (hi.trans (term_mono (le_max_right ..)))
  exact h.below_quarter hy hb ht (by omega) (hm.trans (Nat.mul_le_mul (by omega) (term_mono hh)))

theorem FirstTilt.no_original_loss (h : FirstTilt n z (2*z) y) (hy : 3*z < y)
    (hp : p.Prime) (hq : q.Prime) (hl : 540 ≤ q) (he : p*q=y)
    (hu : 5 ≤ p) : Q 2 q ≤ Q 2 (p*q) ∧ dropAt z y < a p ∧ a p ≤ 13 := by
  have ht := h.semi_binary hy hp hq hl he
  have hs := Nat.mul_le_mul_right q hu
  have hm := semi_mod (prime_iff.mpr hp) (prime_iff.mpr hq)
  rw [he] at hm ⊢
  have hv := (h.less_jump hy).2.trans_le hm
  have hj := (Nat.mul_le_mul_left _ (term_mono (by omega : q ≤ z))).trans_lt hv
  have ha := term_mono (by omega : p ≤ 7)
  rw [show a 7=13 by decide] at ha
  exact ⟨h.above_quarter hy hu (by omega) (by omega) he hm
    (by omega) (by omega) (Or.inr le_rfl),Nat.lt_of_mul_lt_mul_right hj,ha⟩

end A211384Rounding.LastFall

#print axioms A211384Rounding.LastFall.FirstTilt.allowance
#print axioms A211384Rounding.LastFall.FirstTilt.farther
#print axioms A211384Rounding.LastFall.FirstTilt.below_quarter
#print axioms A211384Rounding.LastFall.FirstTilt.above_quarter
#print axioms A211384Rounding.LastFall.FirstTilt.no_original_loss
