import A211384Track22OffsetLFivePlan

/-!
# Three choices of the terminal interval
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}

theorem Prior.off_five_three (h : Prior n) (hx : 10000≤x) (ht : 2*x+100≤t)
    (hn : 2*t<n) (hc : Q 2 t≤b) :
    ∃ y, 5<y ∧ y≤(x+2)/3 ∧ a x≤b*Q 2 ((t+1)/2)*a y := by
  let y := (x+2)/3
  have hy : x≤3*y ∧ 3*y≤x+2 := by unfold y;omega
  obtain ⟨i,hi,h₁,h₂⟩ := ceil_mul (by omega : 0<2*y) (by omega : 0<t)
  rw [Nat.mul_left_comm i 2] at h₁ h₂
  have h₃ := h.fo_compress (by omega : 1<y) (by decide : 0<3) hi (.inl (by decide))
    (by omega : (t+1)/2≤i*y) (by omega) (by omega : t≤2*((t+1)/2)) hn hc
  refine ⟨y,by omega,Nat.le_refl _,?_⟩
  exact Nat.le_trans (term_mono hy.1) (Nat.le_trans (Nat.le_of_eq (quot 3 y).symm)
    (Nat.mul_le_mul_right _ h₃))

theorem off_five_five_fit (hx : 10000≤x) (ht : 2*x+100≤t) (hu : 5*x+100≤24*u) :
    ∃ i y, 0<i ∧ 5<y ∧ y≤u ∧ 25*(y+4)≤10*x ∧ x≤5*y ∧ t≤3*(i*y) ∧ 5*(i*y)≤2*t := by
  let d := (x+4)/5
  have hd : x≤5*d ∧ 5*d≤x+4 := by unfold d;omega
  by_cases h₀ : 25*d≤2*t
  · obtain ⟨i,hi,h₁,h₂⟩ := ceil_mul (by omega : 0<3*d) (by omega : 0<t)
    rw [Nat.mul_left_comm i 3] at h₁ h₂
    have h₃ : 5*(i*d)≤2*t := by
      by_cases hi' : i≤5
      · have := Nat.mul_le_mul_right d hi';omega
      have := Nat.mul_le_mul_right d (by omega : 6≤i)
      omega
    exact ⟨i,d,hi,by omega,by omega,by omega,hd.1,h₁,h₃⟩
  let y := max d ((t+11)/12)
  have h₁ : t≤12*((t+11)/12) ∧ 12*((t+11)/12)≤t+11 := by omega
  refine ⟨4,y,by decide,by unfold y;omega,?_,by unfold y;omega,by unfold y;omega,
    by unfold y;omega,by unfold y;omega⟩
  unfold y
  omega

theorem Prior.off_five_five (h : Prior n) (hx : 10000≤x) (ht : 2*x+100≤t)
    (hu : 5*x+100≤24*u) (hn : 2*t<n) (hc : Q 2 t≤b) :
    ∃ y, 5<y ∧ y≤u ∧ 25*(y+4)≤10*x ∧ a x≤b*Q 3 ((t+2)/3)*a y := by
  obtain ⟨i,y,hi,hy,hl,hc',hh,h₁,h₂⟩ := off_five_five_fit hx ht hu
  have h₃ := h.fo_compress (by omega : 1<y) (by decide : 0<5) hi (.inl (by decide))
    (by omega : (t+2)/3≤i*y) h₂ (by omega : t≤3*((t+2)/3)) hn hc
  refine ⟨y,hy,hl,hc',?_⟩
  exact Nat.le_trans (term_mono hh) (Nat.le_trans (Nat.le_of_eq (quot 5 y).symm)
    (Nat.mul_le_mul_right _ h₃))

theorem Prior.off_five_seven (h : Prior n) (hx : 10000≤x) (ht : 2*x+100≤t)
    (hn : 2*t<n) (hc : Q 2 t≤b) :
    ∃ y, 5<y ∧ y≤(x+6)/7 ∧ a x≤b*Q 5 ((t+4)/5)*a y := by
  let y := (x+6)/7
  have hy : x≤7*y ∧ 7*y≤x+6 := by unfold y;omega
  obtain ⟨i,hi,h₁,h₂⟩ := ceil_mul (by omega : 0<5*y) (by omega : 0<t)
  rw [Nat.mul_left_comm i 5] at h₁ h₂
  have h₃ := h.fo_compress (by omega : 1<y) (by decide : 0<7) hi (.inl (by decide))
    (by omega : (t+4)/5≤i*y) (by omega) (by omega : t≤5*((t+4)/5)) hn hc
  refine ⟨y,by omega,Nat.le_refl _,?_⟩
  exact Nat.le_trans (term_mono hy.1) (Nat.le_trans (Nat.le_of_eq (quot 7 y).symm)
    (Nat.mul_le_mul_right _ h₃))

end A211384Rounding
#print axioms A211384Rounding.Prior.off_five_three
#print axioms A211384Rounding.off_five_five_fit
#print axioms A211384Rounding.Prior.off_five_five
#print axioms A211384Rounding.Prior.off_five_seven
