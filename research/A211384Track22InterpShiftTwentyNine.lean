import A211384Track22InterpShiftTernary

/-!
# Explicit ternary growth
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}

theorem Prior.shift_twentyNine (h : Prior n) (hl : 24≤x) (hn : 3*x<n) :
    29≤Q 3 x := by
  induction x using Nat.strongRecOn with
  | ind x ih =>
    by_cases hh : x<142
    · exact shift_three_table hl hh
    have hv := ih (x-1) (by omega) (by omega) (by omega)
    by_cases hp : IsPrime x
    · have := above (by omega : 1<x)
      exact unit_carry (by decide) (by omega) (prime_step hp (by omega)) (by omega) hv
    apply Nat.le_of_not_lt
    intro hc
    have ht : ∀ d y, 1<d → x=d*y → y≤23 := by
      intro d y hd he
      apply Nat.le_of_not_lt
      intro hy
      have hw := h.scale threePrime (by omega : 1<y) (by omega : 0<d) (.inl (by decide))
        (by rw [←he];exact hn)
      rw [←he] at hw
      have hi := lt_index hd (by omega : 0<y)
      have := ih y (by omega) hy (by omega)
      omega
    have h₀ := shift_three_price (by omega : 142≤x) ht hp
    have h₁ := Nat.mul_le_mul_right (a (x-1)) hv
    have h₂ := Nat.mul_le_mul_right (a x) (by omega : Q 3 x≤28)
    rw [quot] at h₁ h₂
    have h₃ := term_mono (by omega : 3*(x-1)≤3*x)
    have h₄ := step_le (by omega : 3≤x)
    omega

end A211384Rounding
#print axioms A211384Rounding.Prior.shift_twentyNine
