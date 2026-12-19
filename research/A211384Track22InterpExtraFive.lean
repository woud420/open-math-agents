import A211384Track22InterpExtraSeven

/-!
# Square estimates for the pairs involving five
-/
namespace A211384Rounding

variable {s x n : Nat}

theorem interp_extra_five (hs : IsPrime s) (hl : 17≤s) : ExtraFold 5 s := by
  by_cases hh : 53≤s
  · let v := 2*((s+6)/14)+1
    let b := 2*((s+1)/4)+1
    exact ⟨7,4,v,4,b,by unfold v b;omega⟩
  have hc : s=17 ∨ s=19 ∨ s=23 ∨ s=29 ∨ s=31 ∨ s=37 ∨ s=41 ∨ s=43 ∨ s=47 := by
    have := interp_extra_prime_options hs (by omega) (by omega)
    omega
  rcases hc with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ⟨7,4,3,4,9,by decide⟩
  · exact ⟨7,4,3,4,11,by decide⟩
  · exact ⟨8,4,3,4,13,by decide⟩
  · exact ⟨7,4,5,4,15,by decide⟩
  · exact ⟨7,4,5,4,17,by decide⟩
  · exact ⟨8,4,5,4,19,by decide⟩
  · exact ⟨7,4,7,4,21,by decide⟩
  · exact ⟨7,4,7,4,23,by decide⟩
  exact ⟨7,4,7,4,25,by decide⟩

theorem Prior.interp_extra_fifty_five (h : Prior n) (hx : 1<x) (hn : 5*(11*x)≤n) :
    ExtraSquare 5 11 x := by
  have ha := h.product (by decide : 0<5) (by decide : 0<5) hx (.inl (by decide)) (by omega)
  have hb := h.interp_extra_fold hx (by decide : 0<2) (by decide : 0<13)
    (by decide : 0<2) (.inr (by decide)) (by decide : 4≤2*2)
    (by decide : 25≤13*2) (by decide : 2*(13*2)<5*11) (by omega)
  have hc := h.interp_extra_fold hx (by decide : 0<3) (by decide : 0<4)
    (by decide : 0<4) (.inl (by decide)) (by decide : 11≤3*4)
    (by decide : 11≤4*4) (by decide : 3*(4*4)<5*11) (by omega)
  rw [show 5*(5*x)=25*x by omega] at ha
  rw [Nat.mul_assoc 5 11] at hb hc
  unfold ExtraSquare
  apply Nat.le_of_mul_le_mul_right _ (Nat.pow_pos (n:=2) (positive (by omega : 0<x)))
  rw [←Nat.mul_pow,Nat.mul_right_comm,quot,Nat.pow_two (a x),
    ←Nat.mul_assoc _ (a x),Nat.mul_assoc _ (Q 2 x),quot,Nat.pow_two,Nat.pow_two]
  have ht := Nat.mul_le_mul (Nat.mul_le_mul ha hb) hc
  apply Nat.le_of_mul_le_mul_right _ (Nat.mul_pos (positive (by omega : 0<4*x))
    (positive (by omega : 0<25*x)))
  exact Nat.le_trans (Nat.le_of_eq (by ac_rfl)) (Nat.le_trans ht (Nat.le_of_eq (by ac_rfl)))

end A211384Rounding
#print axioms A211384Rounding.interp_extra_five
#print axioms A211384Rounding.Prior.interp_extra_fifty_five
