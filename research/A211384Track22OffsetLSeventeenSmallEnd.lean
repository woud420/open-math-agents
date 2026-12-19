import A211384Track22OffsetLSeventeenSmall

/-!
# Using the upper bound at the last of the three deletion indices
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}

theorem Prior.off_seventeen_small_end (h : Prior n) (hy : 10000≤y)
    (hz : 6*y≤z) (hn : 34*z<n) (hc : Q 2 y≤b) (hf : Q 2 (17*z)≤b) :
    Q 3 ((z+2)/3)*Q 17 y≤b^2*Q 17 z := by
  let u := (z+2)/3
  have hu : z≤3*u ∧ 3*u≤z+2 := by unfold u;omega
  have ha := h.row (by decide : 0<3) (by decide : 0<3) (by omega : 1<u)
    (.inl (by decide)) (by omega)
  have hb := Nat.mul_le_mul ha (term_mono hu.1)
  rw [quot] at hb
  obtain ⟨k,hk,h₁,h₂⟩ := ceil_mul (by omega : 0<2*y) (by omega : 0<3*(3*u))
  have hh := h.off_seventeen_nine (by omega : 2≤y) hk (by omega) hc
  have hv := Nat.mul_le_mul hh (Nat.le_trans hb (term_mono h₁))
  rw [Nat.mul_assoc b,quot] at hv
  have hh' := Nat.mul_le_mul_right (a (17*z)) hf
  rw [quot] at hh'
  apply Nat.le_of_mul_le_mul_right _ (positive (by omega : 0<z))
  rw [Nat.mul_comm _ (Q 17 y),Nat.mul_assoc,Nat.mul_assoc (b^2),quot,
    Nat.pow_two,Nat.mul_assoc b]
  exact Nat.le_trans hv (Nat.mul_le_mul_left _
    (Nat.le_trans (term_mono (by omega)) hh'))

theorem Prior.off_seventeen_small_cost (h : Prior n) (hx : 2≤x) (hi : 1<i)
    (hw : 36*x≤w) (hu : 10000*i≤w) (hy : 35*w≤y) (hz : 6*y≤z) (hn : 34*z<n)
    (hc : Q 2 x≤b) (hf : Q 2 w≤b) (hg : Q 2 (17*w)≤b)
    (hh : Q 2 y≤b) (hj : Q 2 z≤b) (hk : Q 2 (17*z)≤b)
    (hm : Q 17 z≤b^10*(Q 17 y*Q 17 x)) : Q 2 i≤b^17 := by
  have h₁ := h.off_seventeen_small_start hx hi hw hu hy hz (by omega) hc hf hg hh hj
  have h₂ := h.off_seventeen_small_end (by omega) hz hn hh hk
  have h₃ := Nat.mul_le_mul_right (Q 2 i) hm
  rw [Nat.mul_assoc,Nat.mul_assoc,Nat.mul_comm (Q 17 z)] at h₃
  have h₄ := Nat.mul_le_mul_left (Q 17 y) h₁
  rw [Nat.mul_left_comm _ (b^5),Nat.mul_comm _ (Q 3 _)] at h₄
  have h₅ := Nat.le_trans h₄ (Nat.mul_le_mul_left _ h₂)
  apply Nat.le_of_mul_le_mul_right _ (q_pos (by decide : 0<17) (by omega : 0<z))
  rw [show 17=10+(5+2) by decide,Nat.pow_add b,Nat.pow_add b,Nat.mul_assoc,Nat.mul_assoc]
  exact Nat.le_trans h₃ (Nat.mul_le_mul_left _ h₅)

end A211384Rounding
#print axioms A211384Rounding.Prior.off_seventeen_small_end
#print axioms A211384Rounding.Prior.off_seventeen_small_cost
