import A211384Track22InterpShiftLimit

/-!
# Every doubling quotient from 29 onwards is at least twelve before a loss
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}

theorem Prior.shift_quad (h : Prior n) (hl : 170≤v) (hn : 4*v<n) :
    484*a v<a (4*v) := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,h₁,h₂⟩ := shift_data
  have hg {j k : Nat} (hj : 1<j) (hk : 0<k) (he : 484*a j<a (3*j))
      (hv : v≤k*j) (hu : 3*(k*j)≤4*v) : 484*a v<a (4*v) := by
    have hh := h.scale threePrime hj hk (.inl (by decide)) (by omega : 3*(k*j)<n)
    rw [←quot 3 j] at he
    have ht := Nat.mul_lt_mul_of_pos_right (Nat.lt_of_lt_of_le
      (Nat.lt_of_mul_lt_mul_right he) hh) (positive (by omega : 0<k*j))
    rw [quot] at ht
    exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_left _ (term_mono hv))
      (Nat.lt_of_lt_of_le ht (term_mono hu))
  by_cases hh : v≤208
  · exact hg (by decide : 1<104) (by decide : 0<2) h₂ (by omega) (by omega)
  by_cases hh : v≤276
  · exact hg (by decide : 1<92) (by decide : 0<3) h₁ (by omega) (by omega)
  exact hg (by decide : 1<92) (by omega : 0<(v+91)/92) h₁ (by omega) (by omega)

theorem Prior.shift_twelve (h : Prior n) (hl : 29≤x) (hn : 2*x<n) :
    12≤Q 2 x := by
  induction x using Nat.strongRecOn with
  | ind x ih =>
    by_cases hh : x<339
    · exact shift_table hl hh
    apply Nat.le_of_not_lt
    intro hc
    have ht : ShiftLimit x := by
      intro d y hd ho he
      apply Nat.le_of_not_lt
      intro hy
      have hw := h.scale twoPrime (by omega : 1<y) (by omega : 0<d) (.inr ho)
        (by rw [←he];exact hn)
      rw [←he] at hw
      have hv := lt_index hd (by omega : 0<y)
      have := ih y (by omega) hy (by omega)
      omega
    have hm := step_small (by omega : 3≤x) (by omega : Q 2 x≤11)
      (ih (x-1) (by omega) (by omega) (by omega))
    by_cases he : 2∣x
    · obtain ⟨v,rfl⟩ := he
      have hv := ht.even (by omega)
      have hu := h.shift_quad (by omega : 170≤v) (by omega)
      have ha := Nat.mul_le_mul_right (a (2*v)) (show Q 2 (2*v)≤11 by omega)
      rw [quot,←Nat.mul_assoc, show 2*2=4 by decide] at ha
      omega
    have hv := ht.odd (by omega) he
    have hg := term_mono (by omega : 193≤x)
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,hw,_⟩ := shift_data
    rw [Nat.mul_assoc] at hw
    omega

end A211384Rounding
#print axioms A211384Rounding.Prior.shift_quad
#print axioms A211384Rounding.Prior.shift_twelve
