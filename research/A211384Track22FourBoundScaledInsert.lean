import A211384Track22FourBoundScaledSecond

/-!
# Inserting a spare doubling quotient before the middle deletion
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s l : Nat}

theorem Prior.fb_small_insert (h : Prior n) (hy : 1000≤y)
    (hz : 2*y+10≤z) (hn : 26*z<n) (hf : Q 2 y≤b) (hg : Q 2 (13*z)≤b) :
    Q 13 y*Q 2 ((z+1)/2)≤b^2*Q 13 z := by
  let u := (z+1)/2
  have hu : z≤2*u ∧ 2*u≤z+1 := by unfold u;omega
  obtain ⟨j,hj,h₁,h₂⟩ := ceil_mul (by omega : 0<2*y) (by omega : 0<6*u)
  rw [Nat.mul_left_comm j 2] at h₁ h₂
  let d := (13*y+6)/7
  have hd : 13*y≤7*d ∧ 7*d≤13*y+6 := by unfold d;omega
  obtain ⟨e,_,h₃,h₄⟩ := ceil_mul hj (by omega : 0<6*u)
  rw [Nat.mul_comm e j] at h₃ h₄
  have h₅ := Nat.mul_le_mul_left j hy
  rw [Nat.mul_comm j 1000] at h₅
  have h₆ := Nat.mul_le_mul_left j hd.2
  rw [Nat.mul_left_comm j 7,Nat.mul_add,Nat.mul_left_comm j 13,Nat.mul_comm j 6] at h₆
  have h₇ : 7*(j*d)≤26*z := by
    by_cases ht : j≤4
    · have := Nat.mul_le_mul_right d ht
      by_cases hv : j≤3
      · have := Nat.mul_le_mul_right d hv
        omega
      have := Nat.mul_le_mul_right y (by omega : 4≤j)
      omega
    have := Nat.mul_le_mul_right y (by omega : 5≤j)
    omega
  let f := max d e
  have h₈ : 13*y≤7*f ∧ f≤2*y ∧ 6*u≤j*f ∧ 7*(j*f)≤26*z := by
    have h₉ : e≤2*y := by
      apply Nat.le_of_not_lt
      intro hel
      have := Nat.mul_le_mul_left j (show 2*y+1≤e by omega)
      rw [Nat.mul_add,Nat.mul_one,Nat.mul_left_comm j 2] at this
      omega
    by_cases he : d≤e
    · rw [show f=e from Nat.max_eq_right he];omega
    have := Nat.mul_le_mul_left j (Nat.le_of_not_ge he)
    rw [show f=d from Nat.max_eq_left (by omega)]
    omega
  have h₉ := h.row (by decide : 0<7) hj (by omega : 1<f) (.inl (by decide)) (by omega)
  have h₁₀ := Nat.mul_le_mul_right (a y) hf
  rw [quot] at h₁₀
  have h₁₁ := Nat.mul_le_mul_left (Q 7 f) (Nat.le_trans (term_mono h₈.2.1) h₁₀)
  rw [quot,Nat.mul_left_comm] at h₁₁
  have ha : Q 13 y≤b*Q 7 (j*f) := by
    apply Nat.le_of_mul_le_mul_right _ (positive (by omega : 0<y))
    rw [quot,Nat.mul_assoc]
    exact Nat.le_trans (term_mono h₈.1) (Nat.le_trans h₁₁
      (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ h₉)))
  have h₁₂ := h.row (by decide : 0<2) (by decide : 0<3) (by omega : 1<u)
    (.inr (by decide)) (by omega)
  have h₁₃ := Nat.mul_le_mul h₁₂ (term_mono (by omega : z≤3*u))
  rw [quot] at h₁₃
  have h₁₄ := Nat.mul_le_mul_left (Q 7 (j*f)) (Nat.le_trans h₁₃
    (term_mono (by omega : 2*(3*u)≤j*f)))
  rw [quot] at h₁₄
  have h₁₅ := Nat.mul_le_mul_right (a (13*z)) hg
  rw [quot] at h₁₅
  have hh : Q 7 (j*f)*Q 2 u≤b*Q 13 z := by
    apply Nat.le_of_mul_le_mul_right _ (positive (by omega : 0<z))
    rw [Nat.mul_assoc,Nat.mul_assoc,quot]
    exact Nat.le_trans h₁₄ (Nat.le_trans (term_mono (by omega)) h₁₅)
  have h₁₆ := Nat.mul_le_mul_right (Q 2 u) ha
  rw [Nat.mul_assoc] at h₁₆
  rw [Nat.pow_two,Nat.mul_assoc]
  exact Nat.le_trans h₁₆ (Nat.mul_le_mul_left _ hh)

end A211384Rounding
#print axioms A211384Rounding.Prior.fb_small_insert
