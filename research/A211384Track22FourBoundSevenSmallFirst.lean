import A211384Track22FourBoundScaledBound

/-!
# Compressing a sevenfold and a doubling quotient
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s l : Nat}

theorem Prior.fb_seven_small_first (h : Prior n) (hx : 1<x) (hi : 1<i)
    (hw : 10000*x≤w) (hu : 10000*i≤w) (hn : 14*w<n)
    (ha : Q 2 x≤b) (hb : Q 2 w≤b) (hc : Q 2 (7*w)≤b) :
    Q 7 x*Q 2 i≤b^3*Q 3 ((7*w+2)/3) := by
  let d := (w+4)/5
  have hd : w≤5*d ∧ 5*d≤w+4 := by unfold d;omega
  obtain ⟨j,hj,ho₀,h₁,h₂⟩ := odd_above (by omega : 0<2*x) (by omega : 0<d)
  obtain ⟨k,hk,ho,h₃,h₄⟩ := odd_above (by omega : 0<i) (by omega : 0<4*(j*(2*x)))
  have h₅ : Q 7 x≤b*Q 4 (j*(2*x)) := by
    have h₆ := h.row (by decide : 0<4) hj (by omega : 1<2*x) (.inr ho₀) (by omega)
    have h₇ := Nat.mul_le_mul_right (a x) ha
    rw [quot] at h₇
    have h₈ := Nat.mul_le_mul_left (Q 4 (2*x)) h₇
    rw [quot,Nat.mul_left_comm _ b] at h₈
    apply Nat.le_of_mul_le_mul_right _ (positive (by omega : 0<x))
    rw [quot,Nat.mul_assoc]
    exact Nat.le_trans (term_mono (by omega : 7*x≤4*(2*x))) (Nat.le_trans h₈
      (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ h₆)))
  have h₉ := h.row (by decide : 0<2) hk hi (.inr ho) (by omega)
  have h₁₀ := Nat.mul_le_mul_left (Q 4 (j*(2*x))) (term_mono h₁)
  rw [quot] at h₁₀
  have h₁₁ := Nat.mul_le_mul h₉ (Nat.le_trans h₁₀ (term_mono h₃))
  rw [quot] at h₁₁
  have h₁₂ := Nat.mul_le_mul_right (a w) hb
  rw [quot] at h₁₂
  have h₁₃ : Q 4 (j*(2*x))*Q 2 i≤b*Q 5 d := by
    apply Nat.le_of_mul_le_mul_right _ (positive (by omega : 0<d))
    rw [Nat.mul_comm (Q 4 _),Nat.mul_assoc,Nat.mul_assoc,quot]
    exact Nat.le_trans h₁₁ (Nat.le_trans (term_mono (by omega)) (Nat.le_trans h₁₂
      (Nat.mul_le_mul_left _ (term_mono hd.1))))
  have h₁₄ := h.fo_compress (by omega : 1<d) (by decide : 0<5) (by decide : 0<12)
    (.inl (by decide)) (by omega : (7*w+2)/3≤12*d) (by omega)
    (by omega : 7*w≤3*((7*w+2)/3)) (by omega) hc
  have h₁₅ := Nat.mul_le_mul_right (Q 2 i) h₅
  rw [Nat.mul_assoc] at h₁₅
  rw [Nat.pow_succ b 2,Nat.pow_two,Nat.mul_assoc,Nat.mul_assoc]
  exact Nat.le_trans h₁₅ (Nat.mul_le_mul_left _ (Nat.le_trans h₁₃ (Nat.mul_le_mul_left _ h₁₄)))

end A211384Rounding
#print axioms A211384Rounding.Prior.fb_seven_small_first
