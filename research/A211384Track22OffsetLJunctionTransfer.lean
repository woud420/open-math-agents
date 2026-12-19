import A211384Track22OffsetLJunctionSwap

/-!
# A tripling quotient carries all earlier doubling quotients
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}

theorem Prior.off_junction_transfer (h : Prior n) (hx : 1000≤x) (hn : 2*y<n)
    (hc : Q 2 x≤b) (hf : Q 2 y≤b) (hl : 6*x≤y) :
    thirdQ x*halfQ x ≤ b^2*thirdQ y := by
  by_cases hv : y≤11*x
  · by_cases hh : 7*x+20≤y
    · exact h.off_junction_swap (by omega) hn hc hf hh hv
    exact h.off_junction_slot (by omega) hn hc hf (by decide : 0<5)
      (by decide : 0<3) (by decide) (by decide) (by omega) (by omega) (by omega) (by omega)
  obtain ⟨i,hi,ho,h₁,h₂⟩ := odd_above (by omega : 0<(x+1)/2) (by omega : 0<(y+2)/3)
  obtain ⟨j,hj,hr,h₃,h₄⟩ := odd_above (by omega : 0<x)
    (Nat.mul_pos hi (by omega : 0<(x+1)/2))
  have h₅ := Nat.mul_le_mul_left j (by omega : 1000≤x)
  rw [Nat.mul_comm j 1000] at h₅
  have h₆ := Nat.mul_le_mul_left j (by omega : 2*((3*(3*((x+2)/3))+1)/2)≤3*x+7)
  rw [Nat.mul_left_comm,Nat.mul_add,Nat.mul_left_comm j 3,Nat.mul_comm j 7] at h₆
  exact h.off_junction_slot (by omega) hn hc hf hi hj ho hr h₁ h₃ (by omega) (by omega)

theorem off_junction_third (hx : 100≤x) (hc : Q 2 x≤b) (hc' : Q 2 ((x-1)/3)≤b) :
    thirdQ x ≤ b^2*halfQ x := by
  have h₁ := Nat.mul_le_mul_right (a x) hc
  have h₂ := Nat.mul_le_mul_right (a ((x-1)/3)) hc'
  rw [quot] at h₁ h₂
  have hm := Nat.le_trans (term_mono (by omega : 3*((x+2)/3)≤2*x)) (Nat.le_trans h₁
    (Nat.mul_le_mul_left _ (term_mono (by omega : x≤2*((x+1)/2)))))
  have hn := Nat.mul_le_mul_left (Q 2 ((x+1)/2)) (Nat.le_trans
    (term_mono (by omega : (x+1)/2≤2*((x-1)/3))) (Nat.le_trans h₂
    (Nat.mul_le_mul_left _ (term_mono (by omega : (x-1)/3≤(x+2)/3)))))
  rw [quot,Nat.mul_left_comm] at hn
  apply Nat.le_of_mul_le_mul_right _ (positive (by omega : 0<(x+2)/3))
  unfold thirdQ halfQ
  rw [quot,Nat.mul_assoc,Nat.pow_two,Nat.mul_assoc b b]
  exact Nat.le_trans hm (Nat.mul_le_mul_left _ hn)

end A211384Rounding
#print axioms A211384Rounding.Prior.off_junction_transfer
#print axioms A211384Rounding.off_junction_third
