import A211384Track22EndEither

/-!
# Two odd multiples before a binary jump
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem interp_two_fit (ho : ¬2∣s) (hl : 13≤s) :
    ∃ i, 0<i ∧ ¬2∣i ∧ s≤3*i ∧ 2*i+1<s := by
  by_cases h : s≤15
  · exact ⟨5,by omega,by omega,by omega,by omega⟩
  by_cases h : s≤21
  · exact ⟨7,by omega,by omega,by omega,by omega⟩
  exact ⟨2*((s+2)/6)+1,by omega,by omega,by omega,by omega⟩

theorem Prior.interp_two (h : Prior (2*(2*(s*x)))) (ho : ¬2∣s)
    (hl : 13≤s) (hx : 2≤x) :
    ∃ d, 0<d ∧ Q 2 x ^ 2 * a d ≤ a (2*(s*x)-1) ∧
      a (s*x)^2 ≤ a (2*(2*(s*x)))*a d := by
  obtain ⟨i,hi,hi',hh,hj⟩ := interp_two_fit ho hl
  let d := (s*x+2)/3
  have hd : s*x≤3*d ∧ 3*d≤s*x+2 := by unfold d;omega
  have hv := Nat.mul_le_mul_right x hh
  rw [Nat.mul_assoc] at hv
  have ht := Nat.mul_lt_mul_of_pos_right hj (by omega : 0<x)
  have ht' := Nat.mul_le_mul_right x hl
  have hj' : 2*(i*x)≤(2*i+1)*x := by rw [Nat.succ_mul (2*i),Nat.mul_assoc];omega
  have hu := h.row (by decide : 0<2) hi hx (.inr hi') (by omega)
  have hw := h.row (by decide : 0<2) (by omega : 0<2*i+1) hx (.inr (by omega)) (by omega)
  have hr := tri_disjoint (by omega : d≤i*x) hj' (Nat.le_refl _)
  refine ⟨d,by omega,?_,h.end_square (by decide : ¬2∣3) (by omega) hd.1 (by omega)⟩
  rw [Nat.pow_two]
  exact Nat.le_trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul hw hu))
    (Nat.le_trans hr (term_mono (by omega)))

end A211384Rounding
#print axioms A211384Rounding.interp_two_fit
#print axioms A211384Rounding.Prior.interp_two
