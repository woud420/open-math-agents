import A211384Track22FiniteSquareDilationDistinct

/-!
# Four-step localization and an explicit triple-prime reset
-/
namespace A211384Rounding

open Finset
variable {x y i j k p n d b t u v r s m l M J A B C R N W H D : ℕ}


/-- A low doubling quotient with sufficient margin forces a jump in
the last four places, with all suffix growth charged to the cap. -/
theorem DilationSmall.jump (hc : DilationSmall k H (b*r^3)) (h : Prior n)
    (hr : 2≤r) (hx : dilationStart k H^2+4≤x) (hn : 2*x<n) (hb : Q 2 x≤b) :
    ∃ y, x-4<y ∧ y≤x ∧ r*a (y-1)<a y ∧ a y=modulus y ∧
      a x≤r^3*a y ∧ Q 2 y≤b*r^3 ∧ ThreeDistinct y := by
  have ht := hc.size
  have hh : dilationStart k H+4≤x := by
    have := Nat.le_pow (a:=dilationStart k H) (by decide : 0<2)
    omega
  have h₁ : r^4*a (x-4)<a x := by
    apply Nat.lt_of_not_ge
    intro he
    have hi := hc.paid h (by omega : dilationStart k H≤x-4)
      (by omega : 2*(x-4)+8≤2*x) hn
    have hv := Nat.mul_le_mul hb he
    rw [quot,←Nat.mul_assoc] at hv
    apply Nat.not_le_of_lt hi
    exact Nat.le_trans hv (Nat.mul_le_mul_right _ (by
      rw [Nat.mul_pow,←Nat.pow_mul]
      exact Nat.mul_le_mul (Nat.le_pow (by decide)) (Nat.pow_le_pow_right (by omega) (by decide))))
  have h₂ : ∃ y, x-4<y ∧ y≤x ∧ r*a (y-1)<a y ∧ a x≤r^3*a y := by
    have hp (i : ℕ) (hi : i≤3) := Nat.pow_le_pow_right (by omega : 0<r) hi
    have he (i : ℕ) (hi : i≤3) (y : ℕ) (h₁ : a x≤r^i*a y) : a x≤r^3*a y :=
      Nat.le_trans h₁ (Nat.mul_le_mul_right _ (hp _ hi))
    have hf (i y : ℕ) (hi : a x≤r^i*a y) (hj : a y≤r*a (y-1)) :
        a x≤r^(i+1)*a (y-1) := by
      rw [Nat.pow_succ,Nat.mul_assoc]
      exact Nat.le_trans hi (Nat.mul_le_mul_left _ hj)
    have ha : a x≤r^0*a x := by simp
    by_cases h₃ : a x≤r*a (x-1)
    · have u₁ := hf _ _ ha h₃
      by_cases h₄ : a (x-1)≤r*a (x-1-1)
      · have u₂ := hf _ _ u₁ h₄
        by_cases h₅ : a (x-1-1)≤r*a (x-1-1-1)
        · have u₃ := hf _ _ u₂ h₅
          refine ⟨x-1-1-1,by omega,by omega,Nat.lt_of_not_ge fun h₆=>?_,u₃⟩
          exact Nat.not_le_of_lt h₁ (by rw [show x-4=x-1-1-1-1 by omega];exact hf _ _ u₃ h₆)
        exact ⟨x-1-1,by omega,by omega,Nat.lt_of_not_ge h₅,he _ (by decide) _ u₂⟩
      exact ⟨x-1,by omega,by omega,Nat.lt_of_not_ge h₄,he _ (by decide) _ u₁⟩
    exact ⟨x,by omega,by omega,Nat.lt_of_not_ge h₃,he _ (by decide) _ ha⟩
  obtain ⟨y,hy,hy',hj,hi⟩ := h₂
  have hm := reset_large (by omega : 3≤y)
    (Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ hr) hj)
  have hv : Q 2 y≤b*r^3 := by
    apply Nat.le_of_mul_le_mul_right _ (positive (by omega : 0<y))
    rw [quot,Nat.mul_assoc]
    have hl := Nat.mul_le_mul hb hi
    rw [quot] at hl
    exact Nat.le_trans (term_mono (by omega)) hl
  exact ⟨y,hy,hy',hj,hm,hi,hv,hc.distinct h (by omega) (by omega) hv hm⟩

end A211384Rounding
#print axioms A211384Rounding.DilationSmall.jump
