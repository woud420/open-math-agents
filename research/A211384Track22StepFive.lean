import A211384Track22StepRange

/-!
# Every doubling quotient from 19 onwards is at least five before a loss
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}

theorem Prior.step_five (h : Prior n) (hl : 19≤x) (hn : 2*x<n) :
    5≤Q 2 x := by
  induction x using Nat.strongRecOn with
  | ind x ih =>
    by_cases hh : x<130
    · exact step_range hl hh
    apply Nat.le_of_not_lt
    intro hc
    have ht : shortOdd x := by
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
    have hm := step_small (by omega : 3≤x) (by omega : Q 2 x≤4)
      (ih (x-1) (by omega) (by omega) (by omega))
    by_cases he : 2∣x
    · obtain ⟨v,rfl⟩ := he
      have hv := ht.even_bound (by omega)
      have hu := h.step_quad (by omega : 65≤v) (by omega)
      have ha := Nat.mul_le_mul_right (a (2*v)) (show Q 2 (2*v)≤4 by omega)
      rw [quot,←Nat.mul_assoc, show 2*2=4 by decide] at ha
      omega
    have hv := ht.odd_bound (by omega) he
    have hu := gap (by omega : 1≤x)
    omega

end A211384Rounding
#print axioms A211384Rounding.Prior.step_five
