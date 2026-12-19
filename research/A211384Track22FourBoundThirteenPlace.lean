import A211384Track22FourBoundElevenResult

/-!
# Flexible placements for a thirteenfold quotient
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s l : Nat}

theorem fb_thirteen_extra (hx : 1000≤x) (hy : 26*x≤y) :
    ∃ d i, 0<i ∧ 13*x≤9*d ∧ d≤2*x ∧ y≤5*(i*d) ∧ 9*(i*d)≤2*y := by
  obtain ⟨i,hi,h₁,h₂⟩ := ceil_mul (by omega : 0<10*x) (by omega : 0<y)
  rw [Nat.mul_left_comm i 10] at h₁ h₂
  have h₃ := Nat.mul_le_mul_left i hx
  rw [Nat.mul_comm i 1000] at h₃
  have h₄ : 13*(i*x)+8*i≤2*y := by omega
  obtain ⟨d,_,hd,hd'⟩ := ceil_mul (by omega : 0<5*i) (by omega : 0<y)
  rw [Nat.mul_comm d,Nat.mul_assoc] at hd hd'
  have h₅ : d≤2*x := by
    apply Nat.le_of_not_lt
    intro he
    have := Nat.mul_le_mul_left i (show 2*x+1≤d by omega)
    rw [Nat.mul_add,Nat.mul_one,Nat.mul_left_comm] at this
    omega
  let u := (13*x+8)/9
  have h₆ : 13*x≤9*u ∧ 9*u≤13*x+8 := by unfold u;omega
  have h₇ := Nat.mul_le_mul_left i h₆.2
  rw [Nat.mul_left_comm i 9,Nat.mul_add,Nat.mul_left_comm i 13,Nat.mul_comm i 8] at h₇
  by_cases hu : u≤d
  · exact ⟨d,i,hi,by omega,h₅,hd,by omega⟩
  have := Nat.mul_le_mul_left i (by omega : d≤u)
  exact ⟨u,i,hi,by omega,by omega,by omega,by omega⟩

theorem Prior.fb_thirteen_five (h : Prior n) (hx : 1000≤x) (hy : 26*x≤y)
    (hn : 26*y<n) (hc : Q 2 x≤b) (hf : Q 2 y≤b) :
    Q 13 x≤b^2*Q 5 ((y+4)/5) := by
  obtain ⟨d,i,hi,h₁,h₂,h₃,h₄⟩ := fb_thirteen_extra hx hy
  have ha := h.fo_compress (by omega : 1<d) (by decide : 0<9) hi (.inl (by decide))
    (by omega : (y+4)/5≤i*d) h₄ (by omega : y≤5*((y+4)/5)) (by omega) hf
  have hb := Nat.mul_le_mul_right (a x) hc
  rw [quot] at hb
  have hh := Nat.mul_le_mul_left (Q 9 d) (Nat.le_trans (term_mono h₂) hb)
  rw [quot,Nat.mul_left_comm] at hh
  apply Nat.le_of_mul_le_mul_right _ (positive (by omega : 0<x))
  rw [quot,Nat.pow_two,Nat.mul_assoc b b,Nat.mul_assoc b]
  exact Nat.le_trans (term_mono h₁) (Nat.le_trans hh (Nat.mul_le_mul_left _
    (Nat.mul_le_mul_right _ ha)))



theorem fb_thirteen_extra_wide (hx : 1000≤x) (hy : 26*x≤y) :
    ∃ d i, 0<i ∧ 13*x≤9*d ∧ d≤2*x ∧ 21*y≤100*(i*d) ∧ 9*(i*d)≤2*y := by
  obtain ⟨i,hi,h₁,h₂⟩ := ceil_mul (by omega : 0<200*x) (by omega : 0<21*y)
  rw [Nat.mul_left_comm i 200] at h₁ h₂
  have h₃ := Nat.mul_le_mul_left i hx
  rw [Nat.mul_comm i 1000] at h₃
  have h₄ : 13*(i*x)+8*i≤2*y := by omega
  obtain ⟨d,_,hd,hd'⟩ := ceil_mul (by omega : 0<100*i) (by omega : 0<21*y)
  rw [Nat.mul_comm d,Nat.mul_assoc] at hd hd'
  have h₅ : d≤2*x := by
    apply Nat.le_of_not_lt
    intro he
    have := Nat.mul_le_mul_left i (show 2*x+1≤d by omega)
    rw [Nat.mul_add,Nat.mul_one,Nat.mul_left_comm] at this
    omega
  let u := (13*x+8)/9
  have h₆ : 13*x≤9*u ∧ 9*u≤13*x+8 := by unfold u;omega
  have h₇ := Nat.mul_le_mul_left i h₆.2
  rw [Nat.mul_left_comm i 9,Nat.mul_add,Nat.mul_left_comm i 13,Nat.mul_comm i 8] at h₇
  by_cases hu : u≤d
  · exact ⟨d,i,hi,by omega,h₅,hd,by omega⟩
  have := Nat.mul_le_mul_left i (by omega : d≤u)
  exact ⟨u,i,hi,by omega,by omega,by omega,by omega⟩

theorem Prior.fb_thirteen_five_wide (h : Prior n) (hx : 1000≤x) (hy : 26*x≤y)
    (hn : 26*y<n) (hc : Q 2 x≤b) (hf : Q 2 y≤b) :
    Q 13 x≤b^2*Q 5 ((21*y+99)/100) := by
  obtain ⟨d,i,hi,h₁,h₂,h₃,h₄⟩ := fb_thirteen_extra_wide hx hy
  have ha := h.fo_compress (by omega : 1<d) (by decide : 0<9) hi (.inl (by decide))
    (by omega : (21*y+99)/100≤i*d) h₄ (by omega : y≤5*((21*y+99)/100)) (by omega) hf
  have hb := Nat.mul_le_mul_right (a x) hc
  rw [quot] at hb
  have hh := Nat.mul_le_mul_left (Q 9 d) (Nat.le_trans (term_mono h₂) hb)
  rw [quot,Nat.mul_left_comm] at hh
  apply Nat.le_of_mul_le_mul_right _ (positive (by omega : 0<x))
  rw [quot,Nat.pow_two,Nat.mul_assoc b b,Nat.mul_assoc b]
  exact Nat.le_trans (term_mono h₁) (Nat.le_trans hh (Nat.mul_le_mul_left _
    (Nat.mul_le_mul_right _ ha)))

end A211384Rounding
#print axioms A211384Rounding.fb_thirteen_extra
#print axioms A211384Rounding.Prior.fb_thirteen_five
#print axioms A211384Rounding.fb_thirteen_extra_wide
#print axioms A211384Rounding.Prior.fb_thirteen_five_wide
