import A211384Track22FiniteScalePowers
import A211384Track22FiniteInterp

/-!
# Simultaneous clusters at three levels of the jump estimate
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem Peak.scale_four (h : Peak 2 q z) (hz : 27≤z)
    (hs : (test 2 q z).oneSided (a (z-1)+2)) (hf : (test 2 q z).fits (a (z-1)+2))
    (hh : a (z-1)<2*(slots 2 q z+1))
    (hm : 32*multiplier (2*q*z)≤a (Nat.sqrt z)^2) : ScaleNeed z 3 := by
  have ht := h.high_slot (by omega) hs hf hh
  obtain ⟨ha,hb,_⟩ := h.step_resets (by omega) (by omega) hs hf
  intro r x he hr
  subst z
  have hx := Nat.pos_of_mul_pos_left (by omega : 0<r*x)
  exact hr.two_cluster (k:=2) ht.2.1 hx ha hb (h.scale_fourth hz hs hf hh) hm

theorem Peak.scale_five (h : Peak 2 q z) (hz : 27≤z)
    (hs : (test 2 q z).oneSided (a (z-1)+2)) (hf : (test 2 q z).fits (a (z-1)+2))
    (hh : a (z-1)<2*(slots 2 q z+1))
    (hd : d<z) (hu : a z≤Q 2 z*a d)
    (hm : 32*multiplier (2*q*z)^2≤a (Nat.sqrt z)^3) : ScaleNeed z 4 := by
  have ht := h.high_slot (by omega) hs hf hh
  obtain ⟨ha,hb,_⟩ := h.step_resets (by omega) (by omega) hs hf
  intro r x he hr
  subst z
  have hx := Nat.pos_of_mul_pos_left (by omega : 0<r*x)
  exact hr.two_cluster (k:=3) ht.2.1 hx ha hb (h.scale_fifth hz hs hf hh hd hu) hm

theorem scale_raise (ha : 2≤x) (hm : 16*m≤x) :
    32*m≤x^2 ∧ 32*m^2≤x^3 := by
  have h₁ := Nat.mul_le_mul ha hm
  have h₂ := Nat.mul_le_mul hm hm
  rw [←Nat.pow_two,←Nat.mul_assoc] at h₁
  rw [Nat.mul_mul_mul_comm,←Nat.pow_two m,←Nat.pow_two x] at h₂
  exact ⟨h₁,Nat.le_trans (Nat.mul_le_mul_right _ (by decide : 32≤16*16))
    (Nat.le_trans h₂ (by rw [Nat.pow_succ _ 2];exact Nat.le_mul_of_pos_right _ (by omega)))⟩

theorem Peak.scale_combined (h : Peak 2 q z) (hz : 27≤z)
    (hs : (test 2 q z).oneSided (a (z-1)+2)) (hf : (test 2 q z).fits (a (z-1)+2))
    (hh : a (z-1)<2*(slots 2 q z+1))
    (hm : 16*multiplier (2*q*z)≤a (Nat.sqrt z)) :
    ScaleTriple z ∧ ScaleNeed z 3 ∧
      ((∃ d, d<z ∧ a z≤Q 2 z*a d) → ScaleNeed z 4) := by
  have hv : 2≤Nat.sqrt z := Nat.le_sqrt.mpr (by omega)
  have ha := scale_raise (by have := above (by omega : 1<Nat.sqrt z);omega) hm
  refine ⟨h.scale_three hz hs hf hh (.inl hm),h.scale_four hz hs hf hh ha.1,?_⟩
  rintro ⟨d,hd,hu⟩
  exact h.scale_five hz hs hf hh hd hu ha.2

end A211384Rounding
#print axioms A211384Rounding.Peak.scale_four
#print axioms A211384Rounding.Peak.scale_five
#print axioms A211384Rounding.scale_raise
#print axioms A211384Rounding.Peak.scale_combined
