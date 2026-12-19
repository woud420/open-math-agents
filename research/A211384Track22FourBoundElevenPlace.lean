import A211384Track22FourBoundResult

/-!
# Placing elevenfold quotients at ratios of at least twenty-two
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s l : Nat}

theorem fb_eleven_place (hx : 1000≤x) (hy : 22*x≤y) :
    ∃ d i, 0<i ∧ 11*x≤7*d ∧ d≤2*x ∧ y≤4*(i*d) ∧ 7*(i*d)≤2*y := by
  obtain ⟨i,hi,h₁,h₂⟩ := ceil_mul (by omega : 0<8*x) (by omega : 0<y)
  rw [Nat.mul_left_comm i 8] at h₁ h₂
  have h₃ := Nat.mul_le_mul_left i hx
  rw [Nat.mul_comm i 1000] at h₃
  have h₄ : 11*(i*x)+6*i≤2*y := by omega
  obtain ⟨d,_,hd,hd'⟩ := ceil_mul (by omega : 0<4*i) (by omega : 0<y)
  rw [Nat.mul_comm d,Nat.mul_assoc] at hd hd'
  have h₅ : d≤2*x := by
    apply Nat.le_of_not_lt
    intro he
    have := Nat.mul_le_mul_left i (show 2*x+1≤d by omega)
    rw [Nat.mul_add,Nat.mul_one,Nat.mul_left_comm] at this
    omega
  let u := (11*x+6)/7
  have h₆ : 11*x≤7*u ∧ 7*u≤11*x+6 := by unfold u;omega
  have h₇ := Nat.mul_le_mul_left i h₆.2
  rw [Nat.mul_left_comm i 7,Nat.mul_add,Nat.mul_left_comm i 11,Nat.mul_comm i 6] at h₇
  by_cases hu : u≤d
  · exact ⟨d,i,hi,by omega,h₅,hd,by omega⟩
  have := Nat.mul_le_mul_left i (by omega : d≤u)
  exact ⟨u,i,hi,by omega,by omega,by omega,by omega⟩

theorem Prior.fb_eleven_four (h : Prior n) (hx : 1000≤x) (hy : 22*x≤y)
    (hn : 22*y<n) (hc : Q 2 x≤b) (hf : Q 2 y≤b) :
    Q 11 x≤b^2*Q 4 ((y+3)/4) := by
  obtain ⟨d,i,hi,h₁,h₂,h₃,h₄⟩ := fb_eleven_place hx hy
  have ha := h.fo_compress (by omega : 1<d) (by decide : 0<7) hi (.inl (by decide))
    (by omega : (y+3)/4≤i*d) h₄ (by omega : y≤4*((y+3)/4)) (by omega) hf
  have hb := Nat.mul_le_mul_right (a x) hc
  rw [quot] at hb
  have hh := Nat.mul_le_mul_left (Q 7 d) (Nat.le_trans (term_mono h₂) hb)
  rw [quot,Nat.mul_left_comm] at hh
  apply Nat.le_of_mul_le_mul_right _ (positive (by omega : 0<x))
  rw [quot,Nat.pow_two,Nat.mul_assoc b b,Nat.mul_assoc b]
  exact Nat.le_trans (term_mono h₁) (Nat.le_trans hh (Nat.mul_le_mul_left _
    (Nat.mul_le_mul_right _ ha)))

end A211384Rounding
#print axioms A211384Rounding.fb_eleven_place
#print axioms A211384Rounding.Prior.fb_eleven_four
