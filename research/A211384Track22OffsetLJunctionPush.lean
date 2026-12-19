import A211384Track22OffsetLJunctionTransfer

/-!
# Short and long transfers into the next center
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}

theorem off_junction_half (hx : 100≤x) (hc : Q 2 x≤b) :
    halfQ x ≤ b*thirdQ x := by
  have h₁ := Nat.mul_le_mul_right (a x) hc
  rw [quot] at h₁
  apply Nat.le_of_mul_le_mul_right _ (positive (by omega : 0<(x+2)/3))
  unfold thirdQ halfQ
  rw [Nat.mul_assoc,quot]
  exact Nat.le_trans (Nat.mul_le_mul_left _ (term_mono
    (by omega : (x+2)/3≤(x+1)/2))) (Nat.le_trans (Nat.le_of_eq (quot ..))
    (Nat.le_trans (term_mono (by omega : 2*((x+1)/2)≤2*x))
      (Nat.le_trans h₁ (Nat.mul_le_mul_left _ (term_mono (by omega))))))

theorem Prior.off_junction_push (h : Prior n) (hx : 100≤x) (hy : 2*x+100≤y)
    (hn : 2*y<n) (hf : Q 2 y≤b) :
    thirdQ x≤b*halfQ y := by
  obtain ⟨i,hi,h₁,h₂⟩ := ceil_mul (by omega : 0<(x+2)/3) (by omega : 0<(y+1)/2)
  exact h.fo_compress (by omega : 1<(x+2)/3) (by decide : 0<3) hi (.inl (by decide))
    h₁ (by omega) (by omega : y≤2*((y+1)/2)) hn hf

theorem Prior.off_junction_shift (h : Prior n) (hx : 1000≤x) (hy : 6*x≤y)
    (hn : 2*y<n) (hc : Q 2 x≤b) (hf : Q 2 y≤b) :
    halfQ x^2≤b^3*thirdQ y := by
  rw [Nat.pow_two]
  apply Nat.le_trans (Nat.mul_le_mul_right _ (off_junction_half (by omega) hc))
  rw [Nat.mul_assoc,Nat.pow_succ',Nat.mul_assoc b (b^2)]
  exact Nat.mul_le_mul_left _ (h.off_junction_transfer hx hn hc hf hy)

end A211384Rounding
#print axioms A211384Rounding.off_junction_half
#print axioms A211384Rounding.Prior.off_junction_push
#print axioms A211384Rounding.Prior.off_junction_shift
