import A211384Track22InterpExtraOddCases

/-!
# The overlapping pair of seven and thirteen
-/
namespace A211384Rounding

variable {s x n : Nat}

theorem interp_extra_seven (hs : IsPrime s) (hl : 7<s) (hh : s≠13) :
    ExtraStraight 7 s ∨ ExtraFold 7 s := by
  by_cases hh' : 43≤s
  · exact .inl (interp_extra_medium (u:=3) (v:=2) (by decide) (by decide)
      (by decide) (by decide) (by omega) (by simp;omega) (by simp;omega))
  have hc : s=11 ∨ s=17 ∨ s=19 ∨ s=23 ∨ s=29 ∨ s=31 ∨ s=37 ∨ s=41 := by
    have := interp_extra_prime_options hs (by omega) (by omega)
    omega
  rcases hc with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact .inl ⟨3,2,by decide,by decide,⟨3,4,19,by decide⟩,⟨2,3,24,by decide⟩⟩
  · exact .inr ⟨10,5,2,5,9,by decide⟩
  · exact .inr ⟨10,5,2,5,10,by decide⟩
  · exact .inr ⟨10,5,3,5,12,by decide⟩
  · exact .inr ⟨10,5,3,5,15,by decide⟩
  · exact .inr ⟨10,5,4,5,16,by decide⟩
  · exact .inr ⟨10,5,4,5,19,by decide⟩
  exact .inr ⟨9,6,5,5,21,by decide⟩

theorem Prior.interp_extra_pass (h : Prior n) (hx : 1<x)
    (hn : 7*(13*x)≤n) : ExtraSquare 7 13 x := by
  have ha := h.product (by decide : 0<3) (by decide : 0<7) hx (.inl (by decide)) (by omega)
  have hb := h.interp_extra_fold hx (by decide : 0<4) (by decide : 0<11)
    (by decide : 0<2) (.inr (by decide)) (by decide : 7≤4*2)
    (by decide : 3*7≤11*2) (by decide : 4*(11*2)<7*13) (by omega)
  rw [Nat.mul_assoc 3 7,Nat.mul_assoc 7 13] at hb
  have hc := Nat.le_trans
    (Nat.mul_le_mul (term_mono (by omega : 13*x≤3*(5*x))) (term_mono (by omega : 13*x≤3*(5*x))))
    (h.product (by decide : 0<3) (by decide : 0<3) (by omega) (.inl (by decide)) (by omega))
  have hd := h.interp_extra_fold hx (by decide : 0<2) (by decide : 0<15)
    (by decide : 0<3) (.inr (by decide)) (by decide : 5≤2*3)
    (by decide : 45≤15*3) (by decide : 2*(15*3)<7*13) (by omega)
  unfold ExtraSquare
  rw [show 3*(3*(5*x))=45*x by omega] at hc
  rw [Nat.mul_assoc 7 13] at hd
  apply Nat.le_of_mul_le_mul_right _ (Nat.pow_pos (n:=2) (positive (by omega : 0<x)))
  rw [←Nat.mul_pow,Nat.mul_right_comm,quot,Nat.pow_two (a x),
    ←Nat.mul_assoc _ (a x),Nat.mul_assoc _ (Q 2 x),quot,Nat.pow_two,Nat.pow_two]
  have ht := Nat.mul_le_mul (Nat.mul_le_mul ha hb) (Nat.mul_le_mul hc hd)
  have hv := Nat.mul_pos (Nat.mul_pos (positive (by omega : 0<3*x)) (positive (by omega : 0<3*(7*x))))
    (Nat.mul_pos (positive (by omega : 0<45*x)) (positive (by omega : 0<5*x)))
  apply Nat.le_of_mul_le_mul_right _ hv
  exact Nat.le_trans (Nat.le_of_eq (by ac_rfl)) (Nat.le_trans ht (Nat.le_of_eq (by ac_rfl)))

end A211384Rounding
#print axioms A211384Rounding.interp_extra_seven
#print axioms A211384Rounding.Prior.interp_extra_pass
