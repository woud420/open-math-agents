import A211384Track22JointFixedStep

/-!
# A preliminary compression into a single doubling interval
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}

theorem off_nine_fit (hy : 10000≤y) (hz : 2*(19*y)+100≤z) :
    ∃ i d, 0< i ∧ 1<d ∧ d≤2*y ∧ 19*y≤11*d ∧ z≤7*(i*d) ∧ 11*(i*d)≤2*z := by
  by_cases hh : z≤55*y
  · exact ⟨4,max ((19*y+10)/11) ((z+27)/28),by decide,by omega,by omega,
      by omega,by omega,by omega⟩
  obtain ⟨i,hi,h₁,h₂⟩ := ceil_mul (by omega : 0<7*(2*y)) (by omega : 0<z)
  rw [Nat.mul_left_comm i 7] at h₁ h₂
  exact ⟨i,2*y,hi,by omega,by omega,by omega,h₁,by omega⟩

theorem Prior.off_nine_seven (h : Prior n) (hy : 10000≤y) (hz : 2*(19*y)+100≤z)
    (hn : 2*z<n) (hf : Q 2 y≤b) (hg : Q 2 z≤b) :
    Q 19 y≤b^2*Q 7 ((z+6)/7) := by
  obtain ⟨i,d,hi,hd,hy',hz',h₁,h₂⟩ := off_nine_fit hy hz
  have ha := h.fo_compress hd (by decide : 0<11) hi (.inl (by decide))
    (by omega : (z+6)/7≤ i*d) h₂ (by omega : z≤7*((z+6)/7)) hn hg
  have hc := Nat.mul_le_mul_right (a y) hf
  rw [quot] at hc
  have hh := Nat.mul_le_mul ha (Nat.le_trans (term_mono hy') hc)
  rw [quot,←Nat.mul_assoc,Nat.mul_right_comm b,←Nat.pow_two] at hh
  apply Nat.le_of_mul_le_mul_right _ (positive (by omega : 0<y))
  rw [quot]
  exact Nat.le_trans (term_mono hz') hh

end A211384Rounding
#print axioms A211384Rounding.off_nine_fit
#print axioms A211384Rounding.Prior.off_nine_seven
