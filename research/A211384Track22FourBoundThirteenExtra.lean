import A211384Track22FourBoundThirteenPlace

/-!
# A square estimate for ratios from twenty-six
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s l : Nat}

theorem Prior.fb_thirteen_full (h : Prior n) (hx : 1000≤x) (hy : 26*x≤y)
    (hn : 26*y<n) (hc : Q 2 x≤b) (hf : Q 2 y≤b) (hg : Q 2 (13*y)≤b) :
    Q 13 x^2≤b^5*Q 13 y := by
  let d := (y+4)/5
  have hd : y≤5*d ∧ 5*d≤y+4 := by unfold d;omega
  have ha := h.fb_thirteen_five hx hy hn hc hf
  have h₁ := h.row (by decide : 0<5) (by decide : 0<5) (by omega : 1<d)
    (.inr (by decide)) (by omega)
  have h₂ := h.row (by decide : 0<5) (by decide : 0<25) (by omega : 1<d)
    (.inr (by decide)) (by omega)
  have h₃ := Nat.mul_le_mul h₁ (term_mono (by omega : y≤5*d))
  rw [quot] at h₃
  have h₄ := Nat.mul_le_mul h₂ (Nat.le_trans h₃ (term_mono (by omega : 5*(5*d)≤25*d)))
  rw [quot] at h₄
  have h₅ := Nat.mul_le_mul_right (a (13*y)) hg
  rw [quot] at h₅
  have h₆ : Q 5 d^2≤b*Q 13 y := by
    apply Nat.le_of_mul_le_mul_right _ (positive (by omega : 0<y))
    rw [Nat.pow_two,Nat.mul_assoc,Nat.mul_assoc b,quot]
    exact Nat.le_trans h₄ (Nat.le_trans (term_mono (by omega)) h₅)
  have h₇ := Nat.pow_le_pow_left ha 2
  rw [Nat.mul_pow,←Nat.pow_mul] at h₇
  rw [Nat.pow_succ b 4,Nat.mul_assoc]
  exact Nat.le_trans h₇ (Nat.mul_le_mul_left _ h₆)

end A211384Rounding
#print axioms A211384Rounding.Prior.fb_thirteen_full
