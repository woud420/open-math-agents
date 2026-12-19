import A211384Track22StepSixSeed

/-!
# Starting intervals and the odd row at 36
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}

theorem step_six_range (hl : 23≤x) (hu : x<217) : 6≤Q 2 x := by
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈,h₉,h₀,_⟩ := step_six_data
  have f {i j : Nat} (h : 6*a i≤a j) (hi : x≤i) (hj : j≤2*x) : 6≤Q 2 x := by
    apply Nat.le_of_mul_le_mul_right _ (positive (by omega : 0<x))
    rw [quot]
    exact Nat.le_trans (Nat.mul_le_mul_left _ (term_mono hi)) (Nat.le_trans h (term_mono hj))
  by_cases hh : x≤23
  · exact f h₁ hh (by omega)
  by_cases hh : x≤24
  · exact f h₂ hh (by omega)
  by_cases hh : x≤25
  · exact f h₃ hh (by omega)
  by_cases hh : x≤27
  · exact f h₄ hh (by omega)
  by_cases hh : x≤35
  · exact f h₅ hh (by omega)
  by_cases hh : x≤50
  · exact f h₆ hh (by omega)
  by_cases hh : x≤69
  · exact f h₇ hh (by omega)
  by_cases hh : x≤110
  · exact f h₈ hh (by omega)
  by_cases hh : x≤152
  · exact f h₉ hh (by omega)
  exact f h₀ (by omega) (by omega)

theorem Prior.step_six_quad (h : Prior n) (hl : 109≤v) (hn : 4*v<n) :
    100*a v<a (4*v) := by
  let k := (v+35)/36
  have hv : v≤k*36 := by unfold k;omega
  have hu : 3*(k*36)≤4*v := by
    by_cases hh : 108≤v
    · unfold k;omega
    unfold k
    omega
  have hh := h.scale threePrime (by decide : 1<36) (by omega : 0<k)
    (.inl (by decide)) (by omega : 3*(k*36)<n)
  obtain ⟨_,_,_,_,_,_,_,_,_,_,he⟩ := step_six_data
  rw [show 108=3*36 by decide,←quot] at he
  have ht := Nat.mul_lt_mul_of_pos_right (Nat.lt_of_lt_of_le
    (Nat.lt_of_mul_lt_mul_right he) hh) (positive (by omega : 0<k*36))
  rw [quot] at ht
  exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_left _ (term_mono hv))
    (Nat.lt_of_lt_of_le ht (term_mono hu))

end A211384Rounding
#print axioms A211384Rounding.step_six_range
#print axioms A211384Rounding.Prior.step_six_quad
