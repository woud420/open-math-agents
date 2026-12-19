import A211384Track22StepStart

/-!
# Starting intervals and the odd row at 26
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}

theorem step_range (hl : 19≤x) (hu : x<130) : 5≤Q 2 x := by
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈,h₉,_⟩ := step_samples
  have f {i j : Nat} (h : 5*a i≤a j) (hi : x≤i) (hj : j≤2*x) : 5≤Q 2 x := by
    apply Nat.le_of_mul_le_mul_right _ (positive (by omega : 0<x))
    rw [quot]
    exact Nat.le_trans (Nat.mul_le_mul_left _ (term_mono hi)) (Nat.le_trans h (term_mono hj))
  by_cases hh : x≤20
  · exact f h₁ hh (by omega)
  by_cases hh : x≤21
  · exact f h₂ hh (by omega)
  by_cases hh : x≤22
  · exact f h₃ hh (by omega)
  by_cases hh : x≤26
  · exact f h₄ hh (by omega)
  by_cases hh : x≤32
  · exact f h₅ hh (by omega)
  by_cases hh : x≤44
  · exact f h₆ hh (by omega)
  by_cases hh : x≤60
  · exact f h₇ hh (by omega)
  by_cases hh : x≤79
  · exact f h₈ hh (by omega)
  exact f h₉ (by omega) (by omega)

theorem Prior.step_quad (h : Prior n) (hl : 65≤v) (hn : 4*v<n) :
    48*a v<a (4*v) := by
  let k := (v+25)/26
  have hv : v≤k*26 := by unfold k;omega
  have hu : 3*(k*26)≤4*v := by
    by_cases hh : 78≤v
    · unfold k;omega
    unfold k
    omega
  have hh := h.scale threePrime (by decide : 1<26) (by omega : 0<k)
    (.inl (by decide)) (by omega : 3*(k*26)<n)
  obtain ⟨_,_,_,_,_,_,_,_,_,he⟩ := step_samples
  rw [show 78=3*26 by decide,←quot] at he
  have ht := Nat.mul_lt_mul_of_pos_right (Nat.lt_of_lt_of_le
    (Nat.lt_of_mul_lt_mul_right he) hh) (positive (by omega : 0<k*26))
  rw [quot] at ht
  exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_left _ (term_mono hv))
    (Nat.lt_of_lt_of_le ht (term_mono hu))

end A211384Rounding
#print axioms A211384Rounding.step_range
#print axioms A211384Rounding.Prior.step_quad
