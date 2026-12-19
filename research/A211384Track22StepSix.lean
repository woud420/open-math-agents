import A211384Track22StepSixPitch

/-!
# Every doubling quotient from 23 onwards is at least six before a loss
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}

set_option maxRecDepth 30000 in
set_option maxHeartbeats 8000000 in
theorem step_six_last : 6*a 242≤a 434 := by decide +kernel

theorem Prior.step_six (h : Prior n) (hl : 23≤x) (hn : 2*x<n) :
    6≤Q 2 x := by
  induction x using Nat.strongRecOn with
  | ind x ih =>
    by_cases hh : x<243
    · by_cases he : x<217
      · exact step_six_range hl he
      apply Nat.le_of_mul_le_mul_right _ (positive (by omega : 0<x))
      rw [quot]
      exact Nat.le_trans (Nat.mul_le_mul_left _ (term_mono (by omega : x≤242)))
        (Nat.le_trans step_six_last (term_mono (by omega)))
    apply Nat.le_of_not_lt
    intro hc
    have ht : shortSix x := by
      intro d y hd ho he
      have hy := Nat.pos_of_mul_pos_left (by omega : 0<d*y)
      by_cases hh : 1<y
      · have hw := h.scale twoPrime hh (by omega : 0<d) (.inr ho) (by rw [←he];exact hn)
        rw [←he] at hw
        have hv := lt_index hd hy
        have hu := ih y (by omega)
        exact ⟨Nat.lt_of_not_ge fun h₁ => (by have := hu h₁ (by omega);omega),by omega⟩
      have : y=1 := by omega
      subst y
      decide
    have hm := step_small (by omega : 3≤x) (by omega : Q 2 x≤5)
      (ih (x-1) (by omega) (by omega) (by omega))
    by_cases he : 2∣x
    · obtain ⟨v,rfl⟩ := he
      have hv := ht.even_bound (by omega)
      have hu := h.step_six_quad (by omega : 109≤v) (by omega)
      have ha := Nat.mul_le_mul_right (a (2*v)) (show Q 2 (2*v)≤5 by omega)
      rw [quot,←Nat.mul_assoc, show 2*2=4 by decide] at ha
      omega
    have hv := ht.odd_bound (by omega) he
    have hu := gap (by omega : 1≤x)
    omega

end A211384Rounding
#print axioms A211384Rounding.Prior.step_six
