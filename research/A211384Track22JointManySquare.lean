import A211384Track22JointFiveBound

/-!
# A square transfer across two well separated low doubling intervals
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}

theorem many_round (hd : 1<d) (hx : 5*d≤x) :
    ∃ i, 5≤i ∧ ¬2∣i ∧ i*d≤x ∧ x≤(i+2)*d ∧ 2*((i+2)*d)≤3*(i*d) := by
  obtain ⟨j,hj,ho,hl,hu⟩ := odd_above (by omega : 0<d) (by omega : 0<x+1)
  have hh : 7≤j := by
    apply Nat.le_of_not_lt
    intro he
    have := Nat.mul_le_mul_right d (by omega : j≤5)
    omega
  refine ⟨j-2,by omega,by omega,?_,?_,?_⟩
  · rw [Nat.sub_mul];omega
  · rw [show j-2+2=j by omega];omega
  rw [show j-2+2=j by omega,Nat.sub_mul]
  have := Nat.mul_le_mul_right d hh
  omega

theorem Prior.many_shrink (h : Prior n) (hd : 1<d) (hx : 9*d≤2*x)
    (hn : 2*x<n) (hc : Q 2 x≤b) :
    ∃ w, 1<w ∧ 3*w≤2*x ∧ Q 3 d≤b*Q 2 w := by
  obtain ⟨j,hj,hl,hu⟩ := ceil_mul (by omega : 0<2*d) (by omega : 0<x)
  rw [Nat.mul_left_comm] at hl hu
  have hh : 3*(j*d)≤2*x := by
    by_cases he : j≤3
    · have := Nat.mul_le_mul_right d he;omega
    have := Nat.mul_le_mul_right d (by omega : 4≤j)
    omega
  exact ⟨j*d,by omega,hh,h.fo_compress hd (by decide : 0<3) hj (.inl (by decide))
    (Nat.le_refl _) hh hl hn hc⟩

theorem Prior.many_square (h : Prior n) (hd : 1<d) (hx : 5*d≤x) (hy : 9*x≤2*y)
    (hn : 2*y<n) (hc : Q 2 x≤b) (hf : Q 2 y≤b) :
    ∃ w, 1<w ∧ 3*w≤2*y ∧ Q 2 d^2≤b^2*Q 2 w := by
  obtain ⟨i,hi,ho,hl,hu,hh⟩ := many_round hd hx
  have hi' := Nat.le_mul_of_pos_left d (by omega : 0<i)
  have hs := h.straddle hd (by omega : 0<i) (by omega : 0<i+2)
    ho (by omega) hl hu (by omega) hc
  have hv : Q 2 d^2≤b*Q 3 (i*d) := by
    apply Nat.le_of_mul_le_mul_right _ (positive (by omega : 0<i*d))
    rw [Nat.pow_two,Nat.mul_assoc b,quot]
    exact Nat.le_trans hs (Nat.mul_le_mul_left _ (term_mono hh))
  obtain ⟨w,hw,hw',he⟩ := h.many_shrink (by omega : 1<i*d) (by omega) hn hf
  refine ⟨w,hw,hw',?_⟩
  rw [Nat.pow_two b,Nat.mul_assoc]
  exact Nat.le_trans hv (Nat.mul_le_mul_left _ he)

end A211384Rounding
#print axioms A211384Rounding.many_round
#print axioms A211384Rounding.Prior.many_shrink
#print axioms A211384Rounding.Prior.many_square
